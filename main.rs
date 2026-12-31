// StratIQ for Windows: a window onto https://stratiq.win.
// The Riot API key never ships in the app. Only StratIQ and Riot sign-in pages open inside the window; every other link
// opens in your normal browser.
// The app looks for its own signed updates (GitHub releases) and installs one when Update is clicked in Settings.
// The one other thing it does on this PC is the match collector below, and only after it is switched on in the app:
// it saves the match report of games played here and hands the saved file to the StratIQ page. The page can ask for
// these things, by "opening" an address the app catches before it goes anywhere: collector on, collector off, "got that match",
// start with Windows on or off, check for an update and install it. The page has no other access to this PC (no Tauri APIs are enabled for it).
#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

use std::sync::{Arc, Mutex};
use tauri::{Manager, Url, WebviewUrl, WebviewWindowBuilder};
use tauri_plugin_opener::OpenerExt;
use tauri_plugin_updater::UpdaterExt;

const START_URL: &str = "https://stratiq.win/app";
const DESKTOP_PATH: &str = "/__desktop/collector/";
// true while the page showing in the window is a StratIQ page: only then are its requests to the app honoured
static ON_STRATIQ: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true); // the window opens on StratIQ

#[allow(dead_code)]
mod collector {
// ── Match collector ──
// Saves the match report of games played on this PC, the same way the StratIQ logger script does:
//   1. read the Riot Client lockfile (the local port and password the client wrote for this session)
//   2. ask the client on this PC (127.0.0.1) for the signed-in player's session tokens
//   3. read VALORANT's own log for the region, the client version and the match IDs the game itself already asked for
//   4. download each of those match reports once, from the same Riot address the game used
//   5. if it isn't a scrim (custom game or Premier), throw it away and remember not to ask again; otherwise
//      save it, untouched, as SavedLogs/<match id>.json
//   6. if a new match's report came without names, look up ONLY the players this PC hasn't seen before (names-seen.txt),
//      the way the game does for its match history, and save the answer as SavedLogs/<match id>.names. A name is asked for once a month at most.
// It never asks Riot for a list of matches, never touches the game's memory or files, and changes nothing.
// The tokens stay in this process: they are sent to 127.0.0.1 and to pd.<region>.a.pvp.net and nowhere else, and are never written to disk.
// Uses only the standard library; the two web requests go through the curl.exe that ships with Windows.
use std::collections::HashSet;
use std::fs;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

// the platform header the game sends
const CLIENT_PLATFORM: &str = "eyJwbGF0Zm9ybVR5cGUiOiJQQyIsInBsYXRmb3JtT1MiOiJXaW5kb3dzIiwicGxhdGZvcm1PU1ZlcnNpb24iOiIxMC4wLjE5MDQyLjEuMjU2LjY0Yml0IiwicGxhdGZvcm1DaGlwc2V0IjoiVW5rbm93biJ9";
const MAX_MATCH_BYTES: usize = 8 * 1024 * 1024;
const MAX_LOG_READ: u64 = 64 * 1024 * 1024;

fn is_id_char(b: u8) -> bool { b.is_ascii_digit() || (b'a'..=b'f').contains(&b) || b == b'-' }
fn is_match_id(s: &str) -> bool { s.len() == 36 && s.bytes().all(is_id_char) }

fn find(hay: &[u8], needle: &[u8], from: usize) -> Option<usize> {
    if needle.is_empty() || hay.len() < needle.len() || from > hay.len() - needle.len() { return None; }
    (from..=hay.len() - needle.len()).find(|&i| &hay[i..i + needle.len()] == needle)
}
fn take_while(hay: &[u8], from: usize, ok: fn(u8) -> bool) -> &[u8] {
    let mut end = from;
    while end < hay.len() && ok(hay[end]) { end += 1; }
    &hay[from..end]
}
fn text(b: &[u8]) -> String { String::from_utf8_lossy(b).into_owned() }

/// Match IDs the game asked for: /match-details/v1/matches/<id>
pub fn find_match_ids(log: &[u8]) -> Vec<String> {
    let key = b"/match-details/v1/matches/";
    let (mut out, mut at) = (Vec::new(), 0);
    while let Some(i) = find(log, key, at) {
        let id = text(take_while(log, i + key.len(), is_id_char));
        if is_match_id(&id) && out.len() < 500 && out.last() != Some(&id) { out.push(id); }
        at = i + key.len();
    }
    out
}
/// The tournament client's server: "tournament" (a number may follow, as there are several Tournament Realms).
fn is_tournament(r: &[u8]) -> bool { r.len() <= 14 && r.strip_prefix(b"tournament").map(|n| n.iter().all(u8::is_ascii_digit)).unwrap_or(false) }
/// The only servers the tracker uses: pd.<name>.a.pvp.net for na (also LATAM and Brazil), eu, ap, kr, pbe and the tournament client's. Any other is ignored.
fn is_shard(r: &[u8]) -> bool { matches!(r, b"na" | b"eu" | b"ap" | b"kr" | b"pbe") || is_tournament(r) }
/// The server name in the log's last request for a match, when it isn't one the tracker uses. Only the name, for finding out what a new client calls its server.
pub fn other_server(log: &[u8], id: &str) -> Option<String> {
    let i = find(log, format!("/match-details/v1/matches/{}", id).as_bytes(), 0)?;
    let from = log[..i].iter().rposition(|b| !(b.is_ascii_alphanumeric() || *b == b'.' || *b == b'-')).map(|p| p + 1).unwrap_or(0);
    let h = text(&log[from..i]); if h.contains('.') && h.len() <= 80 { Some(h) } else { None }
}
/// The server a match was asked from: the last address in the log for that match.
pub fn shard_of(log: &[u8], id: &str) -> Option<String> {
    let tail = format!(".a.pvp.net/match-details/v1/matches/{}", id);
    let (mut at, mut last) = (0, None);
    while let Some(i) = find(log, tail.as_bytes(), at) {
        let from = log[..i].iter().rposition(|b| !(b.is_ascii_lowercase() || b.is_ascii_digit())).map(|p| p + 1).unwrap_or(0);
        if is_shard(&log[from..i]) && log[..from].ends_with(b"https://pd.") { last = Some(text(&log[from..i])); }
        at = i + tail.len();
    }
    last
}
/// The region, from https://pd.<region>.a.pvp.net/match-details
pub fn find_region(log: &[u8]) -> Option<String> {
    let (key, tail) = (b"https://pd.", b".a.pvp.net/match-details");
    let (mut at, mut last) = (0, None);
    while let Some(i) = find(log, key, at) {
        let start = i + key.len();
        let r = take_while(log, start, |b| b.is_ascii_lowercase() || b.is_ascii_digit());
        if is_shard(r) && log[start + r.len()..].starts_with(tail) { last = Some(text(r)); }
        at = start;
    }
    last
}
fn digits_after(log: &[u8], key: &[u8]) -> Option<String> {
    let i = find(log, key, 0)? + key.len();
    let sp = take_while(log, i, |b| b == b' ' || b == b'\t').len();
    let d = take_while(log, i + sp, |b| b.is_ascii_digit());
    if i + sp + d.len() >= log.len() { return None; }               // the number may be cut off by the end of this read: wait for the rest
    if d.is_empty() || d.len() > 12 { None } else { Some(text(d)) }
}
/// The three parts of the client version: release-<n>, the build number and the changelist
pub fn find_version_parts(log: &[u8]) -> (Option<String>, Option<String>, Option<String>) {
    let (mut release, mut at) = (None, 0);
    while let Some(i) = find(log, b"release-", at) {
        let raw = take_while(log, i + 8, |b| b.is_ascii_digit() || b == b'.');
        let v = text(raw); let v = v.trim_end_matches('.');
        if i + 8 + raw.len() < log.len() && !v.is_empty() && v.len() <= 12 { release = Some(format!("release-{}", v)); break; }
        at = i + 8;
    }
    (release, digits_after(log, b"Build version:"), digits_after(log, b"Changelist:"))
}

/// A string value from a small, flat JSON reply ("key":"value"). Values with escapes are refused.
fn json_str(body: &str, key: &str) -> Option<String> {
    let k = format!("\"{}\"", key);
    let mut at = body.find(&k)? + k.len();
    let rest = body[at..].trim_start();
    at += body[at..].len() - rest.len();
    if !rest.starts_with(':') { return None; }
    let rest2 = rest[1..].trim_start();
    if !rest2.starts_with('"') { return None; }
    let v = &rest2[1..];
    let end = v.find('"')?;
    let v = &v[..end];
    let _ = at;
    if v.is_empty() || v.contains('\\') { None } else { Some(v.to_string()) }
}
fn token_safe(s: &str) -> bool { !s.is_empty() && s.len() < 8192 && s.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'=' | b'+' | b'/')) }

pub fn base64(data: &[u8]) -> String {
    const T: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity((data.len() + 2) / 3 * 4);
    for c in data.chunks(3) {
        let n = (c[0] as u32) << 16 | (*c.get(1).unwrap_or(&0) as u32) << 8 | *c.get(2).unwrap_or(&0) as u32;
        out.push(T[(n >> 18) as usize & 63] as char);
        out.push(T[(n >> 12) as usize & 63] as char);
        out.push(if c.len() > 1 { T[(n >> 6) as usize & 63] as char } else { '=' });
        out.push(if c.len() > 2 { T[n as usize & 63] as char } else { '=' });
    }
    out
}

fn curl_path() -> PathBuf {
    #[cfg(windows)]
    { PathBuf::from(std::env::var("SystemRoot").unwrap_or_else(|_| "C:\\Windows".into())).join("System32").join("curl.exe") }   // the copy that ships with Windows, by full path
    #[cfg(not(windows))]
    { PathBuf::from("curl") }
}
/// Is this match a scrim? Custom games (standard rules) and Premier are; ranked, unrated, deathmatch and the rest are not.
/// The same rule as scrimKind on the site.
pub fn is_scrim(body: &[u8]) -> bool {
    let at = match find(body, b"\"matchInfo\"", 0) { Some(i) => i, None => return false };
    let near = text(&body[at..body.len().min(at + 8192)]);
    let get = |k: &str| json_str(&near, k).or_else(|| json_str(&text(&body[at..]), k));
    if near.contains("\"queueID\"") && json_str(&near, "queueID").as_deref() == Some("premier") { return true; }
    // custom games; and a type we don't know (the tournament client may have its own) as long as no matchmaking queue is named
    let flow = get("provisioningFlowID").unwrap_or_default();
    if flow.is_empty() || ["Matchmaking", "NewPlayerExperience", "ShootingRange", "SkillTest", "Invalid"].contains(&flow.as_str()) { return false; }
    if flow != "CustomGame" && json_str(&near, "queueID").is_some() { return false; }
    let mode = get("gameMode").unwrap_or_default().to_lowercase();
    !["deathmatch", "hurm", "quickbomb", "swiftplay", "spikerush", "gungame", "oneforall", "snowball", "newmap"].iter().any(|m| mode.contains(m))
}
/// Does the report leave any player's name out? (an empty "gameName", or no "gameName" at all)
pub fn names_missing(body: &[u8]) -> bool {
    let key = b"\"gameName\"";
    let (mut at, mut seen) = (0usize, 0usize);
    while let Some(i) = find(body, key, at) {
        seen += 1; at = i + key.len();
        let mut j = at;
        while j < body.len() && (body[j] == b' ' || body[j] == b':' || body[j] == b'\n' || body[j] == b'\r' || body[j] == b'\t') { j += 1; }
        if body.get(j) == Some(&b'"') && body.get(j + 1) == Some(&b'"') { return true; }
    }
    seen == 0
}
/// The players' IDs in a match report: every "subject" value (players, coaches and their round stats), at most 40.
pub fn subjects_in(body: &[u8]) -> Vec<String> {
    let key = b"\"subject\"";
    let (mut out, mut at): (Vec<String>, usize) = (Vec::new(), 0);
    while let Some(i) = find(body, key, at) {
        at = i + key.len();
        let mut j = at;
        while j < body.len() && (body[j] == b' ' || body[j] == b':' || body[j] == b'\n' || body[j] == b'\r' || body[j] == b'\t') { j += 1; }
        if j < body.len() && body[j] == b'"' {
            let id = text(take_while(body, j + 1, is_id_char));
            if is_match_id(&id) && body.get(j + 1 + id.len()) == Some(&b'"') && !out.contains(&id) { out.push(id); if out.len() >= 40 { break; } }
        }
    }
    out
}
/// One GET through curl. The request (address, headers) is passed on standard input, so tokens never show up in a command line.
fn curl_get(url: &str, lines: &[String], insecure: bool) -> Option<(u16, Vec<u8>)> {
    let mut cfg = format!("url = \"{}\"\nsilent\nproto = \"=https\"\nmax-time = 20\nmax-filesize = {}\nwrite-out = \"\\n%{{http_code}}\"\n", url, MAX_MATCH_BYTES);
    if insecure { cfg.push_str("insecure\n"); }
    if url.starts_with("https://127.0.0.1:") { cfg.push_str("noproxy = \"*\"\n"); }
    for l in lines { cfg.push_str(l); cfg.push('\n'); }
    let mut cmd = Command::new(curl_path());
    cmd.args(["-q", "-K", "-"]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
    #[cfg(windows)]
    { use std::os::windows::process::CommandExt; cmd.creation_flags(0x0800_0000); }       // no console window
    let mut child = cmd.spawn().ok()?;
    let wrote = child.stdin.take().map(|mut i| i.write_all(cfg.as_bytes()).is_ok()).unwrap_or(false);
    let out = child.wait_with_output().ok()?;
    if !wrote || !out.status.success() || out.stdout.len() > MAX_MATCH_BYTES + 64 { return None; }      // timed out, cut off or too large: no answer
    let body = out.stdout;
    let cut = body.iter().rposition(|&b| b == b'\n')?;
    let code: u16 = std::str::from_utf8(&body[cut + 1..]).ok()?.trim().parse().ok()?;
    if code == 0 { return None; }
    Some((code, body[..cut].to_vec()))
}

pub struct Paths { pub lockfile: PathBuf, pub esports: Option<PathBuf>, pub log: PathBuf }
impl Paths {
    /// Sign-ins to try for a server, best first. The tournament client is a Riot Client of its own ("Riot Client (Esports)") with its own account.
    fn sign_ins(&self, shard: &str) -> Vec<&Path> {
        let mut v: Vec<&Path> = vec![&self.lockfile];
        if let Some(e) = &self.esports { if is_tournament(shard.as_bytes()) { v.insert(0, e); } else { v.push(e); } }
        v
    }
}
fn esports_folder(n: &str) -> bool { let n = n.to_ascii_lowercase(); n.contains("esports") || n.contains("tournament") }
/// The most recently written <dir>/<folder>/<rest> among the folders whose name fits.
pub fn newest_in(dir: &Path, fits: impl Fn(&str) -> bool, rest: &[&str]) -> Option<PathBuf> {
    fs::read_dir(dir).ok()?.flatten().filter(|e| fits(&e.file_name().to_string_lossy())).filter_map(|e| {
        let p = rest.iter().fold(e.path(), |p, r| p.join(r));
        Some((fs::metadata(&p).ok()?.modified().ok()?, p))
    }).max().map(|(_, p)| p)
}
pub fn game_paths() -> Option<Paths> {
    #[cfg(harness)]
    if let (Ok(l), Ok(g)) = (std::env::var("STRATIQ_TEST_LOCKFILE"), std::env::var("STRATIQ_TEST_LOG")) { return Some(Paths { lockfile: l.into(), esports: None, log: g.into() }); }
    let base = PathBuf::from(std::env::var_os("LOCALAPPDATA")?);
    // The tournament client signs in through its own folder ("Riot Games\\Riot Client (Esports)") and writes the same game log ("VALORANT\\Saved\\Logs").
    let games = base.join("Riot Games");
    Some(Paths {
        lockfile: newest_in(&games, |n| !esports_folder(n), &["Config", "lockfile"]).unwrap_or_else(|| games.join("Riot Client").join("Config").join("lockfile")),
        esports: newest_in(&games, esports_folder, &["Config", "lockfile"]),
        log: newest_in(&base, |n| n.to_ascii_lowercase().starts_with("valorant"), &["Saved", "Logs", "ShooterGame.log"]).unwrap_or_else(|| base.join("VALORANT").join("Saved").join("Logs").join("ShooterGame.log")),
    })
}

struct Tokens { access: String, entitlement: String, subject: String }
/// Steps 1 and 2: the lockfile is "name:pid:port:password:protocol"; the client on this PC hands out the session tokens.
fn session_tokens(lockfile: &Path) -> Result<Tokens, &'static str> {
    let raw = fs::read_to_string(lockfile).map_err(|_| "no-client")?;
    let parts: Vec<&str> = raw.trim().split(':').collect();
    if parts.len() < 5 { return Err("no-client"); }
    let (port, password) = (parts[2], parts[3]);
    if port.is_empty() || port.len() > 5 || !port.bytes().all(|b| b.is_ascii_digit()) || !token_safe(password) { return Err("no-client"); }
    let (code, body) = curl_get(&format!("https://127.0.0.1:{}/entitlements/v1/token", port), &[format!("user = \"riot:{}\"", password)], true).ok_or("no-client")?;
    if code != 200 { return Err("not-signed-in"); }
    let body = text(&body);
    let (access, entitlement) = (json_str(&body, "accessToken").ok_or("not-signed-in")?, json_str(&body, "token").ok_or("not-signed-in")?);
    if !token_safe(&access) || !token_safe(&entitlement) { return Err("not-signed-in"); }
    let subject = json_str(&body, "subject").filter(|s| is_match_id(s)).unwrap_or_default();
    Ok(Tokens { access, entitlement, subject })
}

/// The first sign-in that answers.
fn tokens_for(paths: &Paths, shard: &str) -> Result<Tokens, &'static str> {
    let mut why = "no-client";
    for f in paths.sign_ins(shard) { match session_tokens(f) { Ok(t) => return Ok(t), Err(e) => why = e } }
    Err(why)
}

struct Job { id: String, tries: u32, next: Instant, shard: Option<String> }
struct NameJob { id: String, tries: u32, next: Instant, added: Instant, shard: String, at: u64 }
fn epoch() -> u64 { std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0) }
/// The shortest time between two name lookups (the harness can shorten it to keep its runs quick).
#[cfg(not(harness))]
const NAMES_GAP_SECS: u64 = 15;
#[cfg(harness)]
const NAMES_GAP_SECS: u64 = 3;
/// names-seen.txt: "<player id> <when> <name#tag>", one line per player.
fn load_name_cache(dir: &Path) -> std::collections::HashMap<String, (u64, String)> {
    let raw = fs::read(dir.join("names-seen.txt")).unwrap_or_default();
    if raw.len() > 8 * 1024 * 1024 { return Default::default(); }
    String::from_utf8_lossy(&raw).lines().filter_map(|l| {
        let mut p = l.splitn(3, ' ');
        let (id, at, name) = (p.next()?, p.next()?.parse::<u64>().ok()?, p.next()?.trim());
        if is_match_id(id) && name_ok(name) { Some((id.to_string(), (at, name.to_string()))) } else { None }
    }).take(NAMES_MAX).collect()
}
const NAMES_MAX: usize = 50_000;
/// How long a looked-up name is trusted before it is asked for again (people can change theirs).
const NAME_DAYS: u64 = 30;
fn name_ok(n: &str) -> bool { !n.is_empty() && n.chars().count() <= 40 && !n.chars().any(char::is_control) }
fn json_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2); out.push('"');
    for c in s.chars() { match c { '"' => out.push_str("\\\""), '\\' => out.push_str("\\\\"), c if (c as u32) < 0x20 => out.push(' '), c => out.push(c) } }
    out.push('"'); out
}
/// The JSON string starting at the quote `b[at]`: its text with escapes undone, and where it ends.
fn json_text(b: &[u8], at: usize) -> Option<(String, usize)> {
    let (mut v, mut i): (Vec<u8>, usize) = (Vec::new(), at + 1);
    let hex = |i: usize| b.get(i..i + 4).and_then(|h| std::str::from_utf8(h).ok()).and_then(|h| u32::from_str_radix(h, 16).ok());
    loop {
        match *b.get(i)? {
            b'"' => return Some((String::from_utf8_lossy(&v).into_owned(), i + 1)),
            b'\\' => {
                let e = *b.get(i + 1)?; i += 2;
                match e {
                    b'n' | b'r' | b't' | b'b' | b'f' => v.push(b' '),
                    b'u' => {
                        let mut c = hex(i)?; i += 4;
                        if (0xD800..0xDC00).contains(&c) && b.get(i) == Some(&b'\\') && b.get(i + 1) == Some(&b'u') {
                            if let Some(d) = hex(i + 2).filter(|d| (0xDC00..0xE000).contains(d)) { c = 0x10000 + ((c - 0xD800) << 10) + (d - 0xDC00); i += 6; }
                        }
                        v.extend_from_slice(char::from_u32(c).unwrap_or('\u{FFFD}').to_string().as_bytes());
                    }
                    e => v.push(e),
                }
            }
            c => { v.push(c); i += 1; }
        }
    }
}
/// Riot's name-service answer: [ { "Subject":.., "GameName":.., "TagLine":.. }, .. ] → (subject, game, tag) each.
fn parse_names(b: &[u8]) -> Vec<(String, String, String)> {
    let (mut out, mut cur, mut key, mut i) = (Vec::new(), (String::new(), String::new(), String::new()), String::new(), 0);
    while i < b.len() && out.len() < 60 {
        match b[i] {
            b'{' => { cur = Default::default(); key.clear(); i += 1; }
            b'}' => { if !cur.0.is_empty() { out.push(std::mem::take(&mut cur)); } key.clear(); i += 1; }
            b'"' => {
                let Some((v, next)) = json_text(b, i) else { break }; i = next;
                let is_key = b[i..].iter().find(|c| !c.is_ascii_whitespace()) == Some(&b':');
                if is_key { key = v; } else { match key.as_str() { "Subject" => cur.0 = v, "GameName" => cur.1 = v, "TagLine" => cur.2 = v, _ => {} } key.clear(); }
            }
            _ => i += 1,
        }
    }
    out
}
/// When the game started, in seconds, from the match report.
fn started_at(body: &[u8]) -> Option<u64> {
    let key = b"\"gameStartMillis\""; let mut i = find(body, key, 0)? + key.len();
    while matches!(body.get(i), Some(b' ' | b':' | b'\n' | b'\r' | b'\t')) { i += 1; }
    text(take_while(body, i, |b| b.is_ascii_digit())).parse::<u64>().ok().map(|ms| ms / 1000)
}
/// Only new games count: one that started more than this long before the tracker was switched on is left alone.
const BEFORE_ON_SECS: u64 = 90 * 60;
pub struct Collector {
    dir: PathBuf, pos: u64, carry: Vec<u8>, started: bool, head: Vec<u8>,
    region: Option<String>, release: Option<String>, build: Option<String>, changelist: Option<String>,
    queue: Vec<Job>, known: HashSet<String>, sent: HashSet<String>, pub saved: usize,
    name_cache: std::collections::HashMap<String, (u64, String)>, cache_dirty: bool,
    later: std::collections::HashMap<String, (u32, Instant)>,
    names: Vec<NameJob>, names_sent: HashSet<String>, names_next: Instant, log_path: PathBuf,
}
impl Collector {
    /// `dir` is the app's own data folder: SavedLogs/ and two small lists live there.
    pub fn new(dir: PathBuf) -> Self {
        let _ = fs::create_dir_all(dir.join("SavedLogs"));
        let sent = fs::read_to_string(dir.join("sent.txt")).unwrap_or_default().lines().filter(|l| is_match_id(l)).map(String::from).collect();
        let names_sent = fs::read_to_string(dir.join("names-sent.txt")).unwrap_or_default().lines().filter(|l| is_match_id(l)).map(String::from).collect();
        let name_cache = load_name_cache(&dir);
        // games that turned out not to be scrims: never downloaded a second time
        let skipped: HashSet<String> = fs::read_to_string(dir.join("skipped.txt")).unwrap_or_default().lines().filter(|l| is_match_id(l)).map(String::from).collect();
        let c = Collector { dir, pos: 0, carry: Vec::new(), started: false, head: Vec::new(), region: None, release: None, build: None, changelist: None, queue: Vec::new(), known: skipped, sent, saved: 0, names: Vec::new(), names_sent, names_next: Instant::now(), log_path: PathBuf::new(), name_cache, cache_dirty: false, later: Default::default() };
        for e in fs::read_dir(c.dir.join("SavedLogs")).into_iter().flatten().flatten() { if e.file_name().to_string_lossy().ends_with(".part") { let _ = fs::remove_file(e.path()); } }      // half-written files from a crash
        let _ = fs::remove_file(c.dir.join("names-cache.json"));
        // only matches this tracker saved get their names looked up; if StratIQ was closed before that finished, it carries on (for a day)
        let mut c = c; c.names_load(); c
    }
    /// names-todo.txt: "<match id> <server> <when saved>" for new matches still waiting for their names. Older matches are never added.
    fn names_load(&mut self) {
        let now = epoch();
        for l in fs::read_to_string(self.dir.join("names-todo.txt")).unwrap_or_default().lines().take(20) {
            let p: Vec<&str> = l.split_whitespace().collect();
            if p.len() != 3 || !is_match_id(p[0]) || !is_shard(p[1].as_bytes()) { continue; }
            let Ok(at) = p[2].parse::<u64>() else { continue };
            if at > now || now - at > 24 * 3600 || self.names_of(p[0]).exists() || self.names.iter().any(|n| n.id == p[0]) { continue; }
            self.names.push(NameJob { id: p[0].to_string(), tries: 0, next: Instant::now(), added: Instant::now(), shard: p[1].to_string(), at });
        }
    }
    fn names_keep(&self) {
        let out: String = self.names.iter().map(|n| format!("{} {} {}\n", n.id, n.shard, n.at)).collect();
        let _ = fs::write(self.dir.join("names-todo.txt"), out);
    }
    fn file_of(&self, id: &str) -> PathBuf { self.dir.join("SavedLogs").join(format!("{}.json", id)) }
    fn names_of(&self, id: &str) -> PathBuf { self.dir.join("SavedLogs").join(format!("{}.names", id)) }

    /// Step 3: read what the game has added to its log since the last look.
    fn read_log(&mut self, log: &Path) -> Result<(), &'static str> {
        let mut f = fs::File::open(log).map_err(|_| "no-game")?;
        let size = f.metadata().map_err(|_| "no-game")?.len();
        let mut head = [0u8; 96]; let got = f.read(&mut head).unwrap_or(0); let head = head[..got].to_vec();
        let fresh = size < self.pos || !self.started || self.log_path != log || (!self.head.is_empty() && !head.starts_with(&self.head[..self.head.len().min(head.len()).min(48)]));
        if fresh {                                                           // a new game session starts a new log, maybe after a patch
            self.pos = 0; self.carry.clear(); self.started = true; self.log_path = log.to_path_buf();
            self.release = None; self.build = None; self.changelist = None;
        }
        if self.head.len() < 48 || fresh { self.head = head; }
        if size == self.pos { return Ok(()); }
        let want = (size - self.pos).min(MAX_LOG_READ);
        f.seek(SeekFrom::Start(self.pos)).map_err(|_| "no-game")?;
        let mut buf = Vec::with_capacity(want as usize);
        f.take(want).read_to_end(&mut buf).map_err(|_| "no-game")?;
        self.pos += buf.len() as u64;
        if buf.contains(&0) { buf.retain(|&b| b != 0); }                    // a log saved as UTF-16 reads as plain text once the padding bytes are dropped
        let mut chunk = std::mem::take(&mut self.carry);
        chunk.extend_from_slice(&buf);
        if let Some(r) = find_region(&chunk) { self.region = Some(r); }
        let (rel, build, cl) = find_version_parts(&chunk);
        if self.release.is_none() { self.release = rel; }
        if self.build.is_none() { self.build = build; }
        if self.changelist.is_none() { self.changelist = cl; }
        for id in find_match_ids(&chunk) {
            if shard_of(&chunk, &id).is_none() { self.note_server(&chunk, &id); continue; }      // not on one of its servers: nothing is asked for
            if self.queue.len() < 200 && self.known.insert(id.clone()) && !self.file_of(&id).exists() { self.queue.push(Job { shard: shard_of(&chunk, &id), id, tries: 0, next: Instant::now() }); }
        }
        let keep = chunk.len().min(200);                                    // an address cut in half by the read is finished on the next one
        self.carry = chunk[chunk.len() - keep..].to_vec();
        Ok(())
    }

    /// other-servers.txt: names of servers the tracker saw in the log but doesn't use (at most 10, names only).
    fn note_server(&self, chunk: &[u8], id: &str) {
        let Some(h) = other_server(chunk, id) else { return };
        let f = self.dir.join("other-servers.txt");
        let had = fs::read_to_string(&f).unwrap_or_default();
        if had.lines().count() >= 10 || had.lines().any(|l| l == h) { return; }
        if let Ok(mut f) = fs::OpenOptions::new().create(true).append(true).open(f) { let _ = writeln!(f, "{}", h); }
    }

    /// One look at the log and at most one download. Returns a short status word for the app to show.
    pub fn poll(&mut self) -> &'static str {
        let paths = match game_paths() { Some(p) => p, None => return "no-game" };
        if let Err(e) = self.read_log(&paths.log) { return e; }
        let now = Instant::now();
        let i = match self.queue.iter().position(|j| j.next <= now) {
            Some(i) => i,
            None => { if let Some(st) = self.poll_names(&paths, now) { return st; } return if self.queue.is_empty() { "watching" } else { "waiting" } }
        };
        let (region, version) = match (self.queue[i].shard.as_ref().or(self.region.as_ref()), &self.release, &self.build, &self.changelist) {
            (Some(r), Some(rel), Some(b), Some(c)) => (r.clone(), format!("{}-shipping-{}-{}", rel, b, c)),
            _ => return "waiting",
        };
        let tokens = match tokens_for(&paths, &region) { Ok(t) => t, Err(e) => { self.queue[i].next = now + Duration::from_secs(20); return e; } };
        let id = self.queue[i].id.clone();
        #[allow(unused_mut)]
        let (mut url, mut insecure) = (format!("https://pd.{}.a.pvp.net/match-details/v1/matches/{}", region, id), false);
        #[cfg(harness)]
        println!("ask {}", url);
        #[cfg(harness)]
        if let Ok(base) = std::env::var("STRATIQ_TEST_PD") { url = format!("{}/match-details/v1/matches/{}", base, id); insecure = true; }
        let headers = [
            format!("header = \"Authorization: Bearer {}\"", tokens.access),
            format!("header = \"X-Riot-Entitlements-JWT: {}\"", tokens.entitlement),
            format!("header = \"X-Riot-ClientVersion: {}\"", version),
            format!("header = \"X-Riot-ClientPlatform: {}\"", CLIENT_PLATFORM),
        ];
        let got = curl_get(&url, &headers, insecure);
        self.queue[i].tries += 1;
        let n = self.queue[i].tries as u64;
        // quick at first (a report isn't ready the moment a game ends), then slower and slower for a few hours
        let (wait, limit) = match &got {
            Some((200, body)) if body.len() > 200 && body.first() == Some(&b'{') && body.iter().rev().find(|b| !b.is_ascii_whitespace()) == Some(&b'}') && find(body, b"\"matchInfo\"", 0).is_some() => {
                // step 5: save under the match's own ID, exactly as it arrived
                let head = text(&body[..body.len().min(4096)]);
                let canon = json_str(&head, "matchId").filter(|s| is_match_id(s)).unwrap_or_else(|| id.clone());
                let old = started_at(body).map(|at| at + BEFORE_ON_SECS < on_since(&self.dir)).unwrap_or(false);
                if old || !is_scrim(body) {                                // ranked and the like, and games from before the tracker was switched on: thrown away here. Not saved, no name lookup, never sent
                    if let Ok(mut f) = fs::OpenOptions::new().create(true).append(true).open(self.dir.join("skipped.txt")) { let _ = writeln!(f, "{}", id); }
                    self.known.insert(canon);
                    self.queue.remove(i);
                    return "watching";
                }
                let file = self.file_of(&canon);
                if !file.exists() {
                    let tmp = self.dir.join("SavedLogs").join(format!("{}.part", canon));
                    if fs::write(&tmp, body).is_err() || fs::rename(&tmp, &file).is_err() {
                        let _ = fs::remove_file(&tmp);
                        if self.queue[i].tries >= 4 { let gone = self.queue.remove(i); self.known.remove(&gone.id); } else { self.queue[i].next = now + Duration::from_secs(30); }
                        return "cant-save";
                    }
                }
                if !tokens.subject.is_empty() {
                    if let Ok(mut f) = fs::OpenOptions::new().create(true).append(true).open(self.dir.join("by.txt")) { let _ = writeln!(f, "{} {}", canon, tokens.subject); }
                }
                if !self.names_of(&canon).exists() && !self.names.iter().any(|n| n.id == canon) { self.names.insert(0, NameJob { id: canon.clone(), tries: 0, next: now, added: now, shard: region.clone(), at: epoch() }); self.names_keep(); }
                self.known.insert(canon);
                self.queue.remove(i);
                self.saved += 1;
                return "saved";
            }
            Some((404, _)) => (if n < 12 { 5 } else if n < 22 { 60 } else { 600 }, 40),
            Some((429, _)) => ((60 * n).min(1800), 14),
            Some((400, _)) | Some((401, _)) | Some((403, _)) => (if n < 4 { 30 } else { 900 }, 12),
            _ => (if n < 6 { 15 } else { 300 }, 40),
        };
        if self.queue[i].tries >= limit { let gone = self.queue.remove(i); self.known.remove(&gone.id); return "gave-up"; }      // tried again if the game asks for it in a later session
        self.queue[i].next = now + Duration::from_secs(wait);
        "waiting"
    }

    /// Step 6: one name lookup, for the first match that needs one. None when there was nothing to do.
    /// The same request the game makes to show names (PUT /name-service/v2/players with the player IDs): it only reads.
    fn poll_names(&mut self, paths: &Paths, now: Instant) -> Option<&'static str> {
        let before = self.names.len();
        let r = self.ask_names(paths, now);
        if self.names.len() != before { self.names_keep(); }
        r
    }
    fn ask_names(&mut self, paths: &Paths, now: Instant) -> Option<&'static str> {
        if now < self.names_next { return None; }                          // at least 15 seconds between two name lookups
        let i = self.names.iter().position(|j| j.next <= now)?;
        let (region, version) = match (&self.release, &self.build, &self.changelist) {
            (Some(rel), Some(b), Some(c)) => (self.names[i].shard.clone(), format!("{}-shipping-{}-{}", rel, b, c)),
            _ => return None,
        };
        let id = self.names[i].id.clone();
        let body = match fs::read(self.file_of(&id)) { Ok(b) => b, Err(_) => { self.names.remove(i); return None; } };
        if !names_missing(&body) { self.names.remove(i); return None; }      // the report has its names: no call at all
        let subs = subjects_in(&body);
        if subs.is_empty() { self.names.remove(i); return None; }
        let old = epoch().saturating_sub(NAME_DAYS * 86400);
        let need: Vec<String> = subs.iter().filter(|s| self.name_cache.get(*s).map(|n| n.0 < old).unwrap_or(true)).cloned().collect();
        if need.is_empty() {                                               // every player is already in this PC's cache: no request at all
            if self.write_names_from_cache(&id, &subs) { self.names.remove(i); return Some("named"); }
            self.names.remove(i); return None;
        }
        let tokens = match tokens_for(paths, &region) { Ok(t) => t, Err(e) => { self.names[i].next = now + Duration::from_secs(20); return Some(e); } };
        #[allow(unused_mut)]
        let (mut url, mut insecure) = (format!("https://pd.{}.a.pvp.net/name-service/v2/players", region), false);
        #[cfg(harness)]
        println!("ask {} for {}", url, need.len());
        #[cfg(harness)]
        if let Ok(base) = std::env::var("STRATIQ_TEST_PD") { url = format!("{}/name-service/v2/players", base); insecure = true; }
        let ids = need.iter().map(|s| format!("\\\"{}\\\"", s)).collect::<Vec<_>>().join(",");
        let lines = [
            "request = \"PUT\"".to_string(),
            format!("data-raw = \"[{}]\"", ids),
            "header = \"Content-Type: application/json\"".to_string(),
            format!("header = \"Authorization: Bearer {}\"", tokens.access),
            format!("header = \"X-Riot-Entitlements-JWT: {}\"", tokens.entitlement),
            format!("header = \"X-Riot-ClientVersion: {}\"", version),
            format!("header = \"X-Riot-ClientPlatform: {}\"", CLIENT_PLATFORM),
        ];
        self.names[i].tries += 1;
        self.names_next = now + Duration::from_secs(NAMES_GAP_SECS);
        match curl_get(&url, &lines, insecure) {
            Some((200, ans)) if ans.len() < 256 * 1024 && ans.first() == Some(&b'[') && ans.iter().rev().find(|b| !b.is_ascii_whitespace()) == Some(&b']') => {
                for (sub, g, t) in parse_names(&ans) { if is_match_id(&sub) && !g.is_empty() { self.cache_put(sub, if t.is_empty() { g } else { format!("{}#{}", g, t) }); } }
                self.save_name_cache();
                if self.write_names_from_cache(&id, &subs) { self.names.remove(i); return Some("named"); }
                // couldn't write the merged file: fall back to saving Riot's answer as-is
                let tmp = self.dir.join("SavedLogs").join(format!("{}.names.part", id));
                if fs::write(&tmp, &ans).is_ok() && fs::rename(&tmp, self.names_of(&id)).is_ok() { self.names.remove(i); return Some("named"); }
                let _ = fs::remove_file(&tmp);
            }
            Some((429, _)) => { self.names[i].next = now + Duration::from_secs(60); return Some("waiting"); }
            _ => {}
        }
        let n = self.names[i].tries;
        if n >= 12 { self.names.remove(i); self.write_names_from_cache(&id, &subs); }      // no answer for over an hour: at least the names this PC already knows
        else { self.names[i].next = now + Duration::from_secs(if n < 4 { 20 } else { 600 }); }
        Some("waiting")
    }
    fn cache_put(&mut self, id: String, full: String) {
        if !name_ok(&full) || !is_match_id(&id) { return; }
        if !self.name_cache.contains_key(&id) && self.name_cache.len() >= NAMES_MAX {        // full: the longest unseen tenth makes room
            let mut at: Vec<u64> = self.name_cache.values().map(|v| v.0).collect(); at.sort_unstable();
            let line = at[at.len() / 10]; self.name_cache.retain(|_, v| v.0 > line);
            if self.name_cache.len() >= NAMES_MAX { self.name_cache.clear(); }
        }
        self.name_cache.insert(id, (epoch(), full)); self.cache_dirty = true;
    }
    fn save_name_cache(&mut self) {
        if !self.cache_dirty { return; }
        let out: String = self.name_cache.iter().map(|(id, (at, n))| format!("{} {} {}\n", id, at, n)).collect();
        let tmp = self.dir.join("names-seen.txt.part");
        if fs::write(&tmp, out).is_ok() && fs::rename(&tmp, self.dir.join("names-seen.txt")).is_ok() { self.cache_dirty = false; }
    }
    /// Write SavedLogs/<id>.names from the cache, in Riot's name-service shape, for the players the cache knows.
    fn write_names_from_cache(&self, id: &str, subs: &[String]) -> bool {
        let mut out = String::from("[");
        for s in subs { if let Some((_, full)) = self.name_cache.get(s) {
            let (g, t) = match full.rsplit_once('#') { Some((g, t)) => (g, t), None => (full.as_str(), "") };
            if out.len() > 1 { out.push(','); }
            out.push_str(&format!("{{\"Subject\":{},\"GameName\":{},\"TagLine\":{}}}", json_quote(s), json_quote(g), json_quote(t)));
        } }
        out.push(']');
        if out.len() <= 2 { return false; }                               // cache had none of them after all
        let tmp = self.dir.join("SavedLogs").join(format!("{}.names.part", id));
        fs::write(&tmp, out).is_ok() && fs::rename(&tmp, self.names_of(id)).is_ok()
    }
    /// A new match waits up to a minute for its names, so they go to the site together; after that it goes without them.
    pub fn names_pending(&self, id: &str) -> bool { self.names.iter().any(|n| n.id == id && n.added.elapsed() < Duration::from_secs(60)) }
    /// The looked-up names for a match, if there are any.
    pub fn names_for(&self, id: &str) -> Option<Vec<u8>> { fs::read(self.names_of(id)).ok().filter(|b| !b.is_empty() && b.len() < 256 * 1024) }
    /// A match the site already has, whose names were looked up afterwards and not handed over yet.
    pub fn next_names_unsent(&self) -> Option<(String, Vec<u8>)> {
        let d = fs::read_dir(self.dir.join("SavedLogs")).ok()?;
        for e in d.flatten() {
            let Some(id) = e.file_name().into_string().ok().and_then(|n| n.strip_suffix(".names").map(String::from)) else { continue };
            if !is_match_id(&id) || !self.sent.contains(&id) || self.names_sent.contains(&id) { continue; }
            if let Some(b) = self.names_for(&id) { return Some((id, b)); }
        }
        None
    }
    /// The site has these names: don't hand them over again.
    pub fn names_ack(&mut self, id: &str) {
        if !is_match_id(id) || !self.names_sent.insert(id.to_string()) { return; }
        if let Ok(mut f) = fs::OpenOptions::new().create(true).append(true).open(self.dir.join("names-sent.txt")) { let _ = writeln!(f, "{}", id); }
    }

    /// The oldest saved match the site hasn't confirmed yet: (match ID, the file as saved, the player who was signed in on this PC).
    pub fn next_unsent(&self) -> Option<(String, Vec<u8>, String)> {
        let mut files: Vec<(std::time::SystemTime, String)> = fs::read_dir(self.dir.join("SavedLogs")).ok()?.flatten().filter_map(|e| {
            let name = e.file_name().into_string().ok()?;
            let id = name.strip_suffix(".json")?.to_string();
            if !is_match_id(&id) || self.sent.contains(&id) || self.names_pending(&id) || self.later.get(&id).map(|l| l.1 > Instant::now()).unwrap_or(false) { return None; }
            let meta = e.metadata().ok()?;
            if meta.len() == 0 || meta.len() > MAX_MATCH_BYTES as u64 { return None; }
            Some((meta.modified().ok()?, id))
        }).collect();
        files.sort();
        let id = files.into_iter().next()?.1;
        let body = fs::read(self.file_of(&id)).ok()?;
        if body.len() > MAX_MATCH_BYTES { return None; }
        let by = fs::read_to_string(self.dir.join("by.txt")).unwrap_or_default().lines().rev()
            .find_map(|l| l.strip_prefix(id.as_str()).map(|r| r.trim().to_string())).filter(|s| is_match_id(s)).unwrap_or_default();
        Some((id, body, by))
    }
    /// The site didn't take this match: offer the others first, and this one again later (2 minutes, then longer, up to an hour).
    pub fn put_off(&mut self, id: &str) {
        let n = self.later.get(id).map(|l| l.0).unwrap_or(0) + 1;
        self.later.insert(id.to_string(), (n, Instant::now() + Duration::from_secs((60 << n.min(6)).min(3600))));
    }
    /// The site has the match (or has no use for it): don't offer it again. The saved file stays.
    pub fn ack(&mut self, id: &str) {
        if !is_match_id(id) || !self.sent.insert(id.to_string()) { return; }
        if let Ok(mut f) = fs::OpenOptions::new().create(true).append(true).open(self.dir.join("sent.txt")) { let _ = writeln!(f, "{}", id); }
        if self.names_of(id).exists() { self.names_ack(id); }               // its names went with it
    }
}

/// The on/off choice, kept in the app's data folder. Off until the person turns it on.
pub fn is_on(dir: &Path) -> bool { fs::read_to_string(dir.join("collector.txt")).map(|s| s.trim() == "on").unwrap_or(false) }
/// When the tracker was last switched on. An app updated while it was on starts counting from its first look.
pub fn on_since(dir: &Path) -> u64 {
    let f = dir.join("collector-since.txt");
    if let Some(at) = fs::read_to_string(&f).ok().and_then(|s| s.trim().parse::<u64>().ok()) { return at; }
    let now = epoch(); let _ = fs::write(f, now.to_string()); now
}
pub fn set_on(dir: &Path, on: bool) { let _ = fs::create_dir_all(dir); if on && !is_on(dir) { let _ = fs::write(dir.join("collector-since.txt"), epoch().to_string()); } let _ = fs::write(dir.join("collector.txt"), if on { "on" } else { "off" }); }
}

// ── Start with Windows ── off until it is switched on in Settings. It is the ordinary per-user list Windows shows under
// Task Manager > Startup apps, so it can be turned off there too. The uninstaller removes the entry.
const STARTUP_ARG: &str = "--startup";
#[cfg(windows)]
mod startup {
    use std::ffi::c_void;
    const HKCU: isize = 0x8000_0001u32 as i32 as isize;
    const RUN: &str = "Software\\Microsoft\\Windows\\CurrentVersion\\Run";
    const APPROVED: &str = "Software\\Microsoft\\Windows\\CurrentVersion\\Explorer\\StartupApproved\\Run"; // where Task Manager keeps its own on/off
    const NAME: &str = "StratIQ";
    #[link(name = "advapi32")]
    extern "system" {
        fn RegSetKeyValueW(key: isize, sub: *const u16, name: *const u16, kind: u32, data: *const c_void, len: u32) -> i32;
        fn RegDeleteKeyValueW(key: isize, sub: *const u16, name: *const u16) -> i32;
        fn RegGetValueW(key: isize, sub: *const u16, name: *const u16, flags: u32, kind: *mut u32, data: *mut c_void, len: *mut u32) -> i32;
    }
    fn w(s: &str) -> Vec<u16> { s.encode_utf16().chain(Some(0)).collect() }
    fn command() -> Option<String> { Some(format!("\"{}\" {}", std::env::current_exe().ok()?.to_str()?, super::STARTUP_ARG)) }
    fn entry() -> Option<String> {
        let mut buf = [0u16; 2048];
        let mut len = (buf.len() * 2) as u32; // in bytes
        let ok = unsafe { RegGetValueW(HKCU, w(RUN).as_ptr(), w(NAME).as_ptr(), 0x2, std::ptr::null_mut(), buf.as_mut_ptr().cast(), &mut len) } == 0; // 0x2: text only
        ok.then(|| String::from_utf16_lossy(&buf[..(len as usize / 2).min(buf.len())]).trim_end_matches('\0').to_string())
    }
    fn blocked() -> bool {
        let mut buf = [0u8; 64];
        let mut len = buf.len() as u32;
        let ok = unsafe { RegGetValueW(HKCU, w(APPROVED).as_ptr(), w(NAME).as_ptr(), 0x8, std::ptr::null_mut(), buf.as_mut_ptr().cast(), &mut len) } == 0; // 0x8: bytes only
        ok && len > 0 && buf[0] & 1 == 1
    }
    pub fn is_on() -> bool { entry().is_some() && !blocked() }
    pub fn set(on: bool) {
        unsafe {
            if on {
                let Some(cmd) = command() else { return };
                let v = w(&cmd);
                RegSetKeyValueW(HKCU, w(RUN).as_ptr(), w(NAME).as_ptr(), 1, v.as_ptr().cast(), (v.len() * 2) as u32);
                RegDeleteKeyValueW(HKCU, w(APPROVED).as_ptr(), w(NAME).as_ptr()); // switched on here after being turned off in Task Manager
            } else {
                RegDeleteKeyValueW(HKCU, w(RUN).as_ptr(), w(NAME).as_ptr());
            }
        }
    }
    /// If the app was installed somewhere else since, point the entry at where it is now. Leaves an "off" from Task Manager alone.
    pub fn refresh() { if is_on() && entry() != command() { set(true); } }
}
#[cfg(not(windows))]
mod startup {
    pub fn is_on() -> bool { false }
    pub fn set(_on: bool) {}
    pub fn refresh() {}
}
/// At sign-in the network is often not up yet, and the window would be left on an error page: once StratIQ can be reached, open it again.
fn reload_when_online(app: tauri::AppHandle) {
    use std::net::{TcpStream, ToSocketAddrs};
    let reach = || ("stratiq.win", 443).to_socket_addrs().ok().map(|mut a| a.any(|a| TcpStream::connect_timeout(&a, std::time::Duration::from_secs(4)).is_ok())).unwrap_or(false);
    if reach() { return; }
    for _ in 0..720 { // up to an hour
        std::thread::sleep(std::time::Duration::from_secs(5));
        if reach() {
            if let (Some(w), Ok(u)) = (app.get_webview_window("main"), START_URL.parse()) { let _ = w.navigate(u); }
            return;
        }
    }
}

fn on_stratiq(url: &Url) -> bool {
    url.scheme() == "https" && url.port().is_none() && url.username().is_empty() && url.password().is_none()
        && matches!(url.host_str(), Some("stratiq.win") | Some("www.stratiq.win"))
}

fn allowed_inside(url: &Url) -> bool {
    match url.scheme() {
        "https" => {
            let host = url.host_str().unwrap_or("");
            on_stratiq(url) || (url.port().is_none() && (host == "riotgames.com" || host.ends_with(".riotgames.com"))) // Riot sign-in (RSO)
        }
        "about" | "blob" => true, // blank pages and in-page downloads
        _ => false,
    }
}

/// A play from the Playbook: a page on ValoPlant.
fn on_valoplant(url: &Url) -> bool {
    url.scheme() == "https" && url.port().is_none() && url.username().is_empty() && url.password().is_none()
        && matches!(url.host_str(), Some("valoplant.gg") | Some("www.valoplant.gg"))
}
/// Shows a play in one window attached to StratIQ (it stays above it, and closes with it), used again for the next play.
/// It is an ordinary web page there: it gets nothing from this app. If the window can't be opened, the play opens in the browser.
/// Runs on a thread of its own, because a window can't be made while another one is handling an event.
/// Links that ask for a window of their own (Discord, for one) open in the person's browser. The app never opens extra windows for a page.
fn in_browser(app: &tauri::AppHandle, url: &Url) -> tauri::webview::NewWindowResponse<tauri::Wry> {
    if matches!(url.scheme(), "https" | "mailto") && desktop_request(url).is_none() {
        let _ = app.opener().open_url(url.as_str(), None::<&str>);
    }
    tauri::webview::NewWindowResponse::Deny
}
fn show_play(app: tauri::AppHandle, url: Url) {
    if let Some(w) = app.get_webview_window("play") {
        if w.navigate(url.clone()).is_ok() {
            let _ = w.unminimize();
            let _ = w.set_focus();
            return;
        }
    }
    let (links, links2) = (app.clone(), app.clone());
    let mut b = WebviewWindowBuilder::new(&app, "play", WebviewUrl::External(url.clone()))
        .title("ValoPlant")
        .inner_size(1240.0, 780.0)
        .min_inner_size(640.0, 480.0)
        .center()
        .on_new_window(move |u, _| in_browser(&links2, &u))
        .on_navigation(move |u| {
            if on_valoplant(u) || matches!(u.scheme(), "about" | "blob") {
                return true;
            }
            if u.scheme() == "https" {
                let _ = links.opener().open_url(u.as_str(), None::<&str>); // anything else goes to the browser
            }
            false
        });
    if let Some(main) = app.get_webview_window("main") {
        b = match b.parent(&main) {
            Ok(b) => b,
            Err(_) => { let _ = app.opener().open_url(url.as_str(), None::<&str>); return; }
        };
    }
    if b.build().is_err() {
        let _ = app.opener().open_url(url.as_str(), None::<&str>);
    }
}

/// What the StratIQ page asked the app for: "on", "off" or "ack/<match id>".
fn desktop_request(url: &Url) -> Option<String> {
    if !on_stratiq(url) {
        return None;
    }
    url.path().strip_prefix(DESKTOP_PATH).map(|s| s.to_string())
}

// waits on a plain thread, so no extra async library is needed
// ── Updates ── what the Settings page shows: (state, newest version). States: idle, checking, latest, available, installing, error.
static UPDATE: Mutex<(&'static str, String)> = Mutex::new(("idle", String::new()));
fn set_update(state: &'static str, next: &str) {
    if let Ok(mut u) = UPDATE.lock() {
        *u = (state, next.chars().filter(|c| c.is_ascii_alphanumeric() || ".-+".contains(*c)).take(24).collect());
    }
}
/// Looks for a newer StratIQ app. It is only downloaded and installed when the Update button was clicked; then the app restarts.
/// Updates are signed: anything not signed with the StratIQ key is refused.
async fn run_update(app: tauri::AppHandle, install: bool) {
    let mut before;
    let mut waited = 0;
    loop {
        before = UPDATE.lock().map(|u| u.clone()).unwrap_or(("idle", String::new()));
        if before.0 == "installing" || (before.0 == "checking" && (!install || waited > 90)) {
            return; // one at a time
        }
        if before.0 != "checking" {
            break;
        }
        waited += 1; // Update was clicked during a check: it goes right after it
        tokio_sleep(std::time::Duration::from_millis(500)).await;
    }
    if let Ok(mut u) = UPDATE.lock() {
        u.0 = if install { "installing" } else { "checking" };
    }
    // offline during a routine check: an update that was found earlier is still there
    let failed = || if !install && before.0 == "available" { set_update("available", &before.1) } else { set_update("error", "") };
    let Ok(updater) = app.updater_builder().timeout(std::time::Duration::from_secs(30)).build() else { return failed() };
    match updater.check().await {
        Ok(Some(mut update)) => {
            if !install {
                return set_update("available", &update.version);
            }
            update.timeout = Some(std::time::Duration::from_secs(900)); // a download that stalls ends in an error, not a spinner
            if update.download_and_install(|_, _| {}, || {}).await.is_ok() {
                app.restart();
            }
            set_update("error", "");
        }
        Ok(None) => set_update("latest", ""),
        Err(_) => failed(),
    }
}

async fn tokio_sleep(d: std::time::Duration) {
    let _ = tauri::async_runtime::spawn_blocking(move || std::thread::sleep(d)).await;
}

fn main() {
    tauri::Builder::default()
        // opening StratIQ again just brings the open window to the front
        .plugin(tauri_plugin_single_instance::init(|app, _args, _cwd| {
            if let Some(w) = app.get_webview_window("main") {
                let _ = w.unminimize();
                let _ = w.show();
                let _ = w.set_focus();
            }
        }))
        .plugin(tauri_plugin_opener::init())
        .plugin(tauri_plugin_updater::Builder::new().build())
        .setup(|app| {
            let handle = app.handle().clone();
            let links = app.handle().clone();
            let data_dir = app.path().app_config_dir().unwrap_or_else(|_| std::env::temp_dir().join("StratIQ"));
            let acks: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
            let (dir_nav, acks_nav) = (data_dir.clone(), acks.clone());
            // opened by Windows at sign-in: wait minimized in the taskbar. Not after an update, which restarts the app the way it was started.
            let updated = std::fs::remove_file(data_dir.join("updating.txt")).is_ok();
            let quiet = std::env::args().any(|a| a == STARTUP_ARG);
            startup::refresh();
            if quiet {
                let app = app.handle().clone();
                std::thread::spawn(move || reload_when_online(app));
            }
            let window = WebviewWindowBuilder::new(app, "main", WebviewUrl::External(START_URL.parse().expect("valid start URL")))
                .title("StratIQ")
                .inner_size(1440.0, 900.0)
                .min_inner_size(1024.0, 680.0)
                .center()
                .focused(!quiet || updated)
                .initialization_script("if (location.origin === 'https://stratiq.win' || location.origin === 'https://www.stratiq.win') window.__STRATIQ_DESKTOP__ = { collector: 1, plays: 1 };")
                .on_new_window(move |u, _| in_browser(&links, &u))
                .on_navigation(move |url| {
                    if let Some(req) = desktop_request(url) {
                        if !ON_STRATIQ.load(std::sync::atomic::Ordering::Relaxed) {
                            return false; // asked for by a page that isn't StratIQ: ignored
                        }
                        match req.as_str() {
                            "on" => collector::set_on(&dir_nav, true),
                            "off" => collector::set_on(&dir_nav, false),
                            "startup-on" => startup::set(true),
                            "startup-off" => startup::set(false),
                            "update-check" | "update-install" => {
                                if req == "update-install" {
                                    let _ = std::fs::create_dir_all(&dir_nav);
                                    let _ = std::fs::write(dir_nav.join("updating.txt"), "1");
                                }
                                tauri::async_runtime::spawn(run_update(handle.clone(), req == "update-install"));
                            }
                            "play" => {                                      // a play from the Playbook: play?u=<its ValoPlant address>
                                let u = url.query_pairs().find(|(k, _)| k == "u").and_then(|(_, v)| v.parse::<Url>().ok());
                                if let Some(u) = u.filter(on_valoplant) {
                                    let app = handle.clone();
                                    std::thread::spawn(move || show_play(app, u));
                                }
                            }
                            other => {
                                if let Some(id) = other.strip_prefix("ack/") {
                                    if let Ok(mut list) = acks_nav.lock() {
                                        if list.len() < 16 {
                                            list.push(id.to_string());
                                        }
                                    }
                                } else if let Some(id) = other.strip_prefix("names-ack/") {
                                    if let Ok(mut list) = acks_nav.lock() {
                                        if list.len() < 16 {
                                            list.push(format!("names:{}", id));
                                        }
                                    }
                                }
                            }
                        }
                        return false; // handled here: the window stays on the page it was on
                    }
                    if allowed_inside(url) {
                        if url.scheme() == "https" {
                            ON_STRATIQ.store(on_stratiq(url), std::sync::atomic::Ordering::Relaxed);
                        }
                        return true;
                    }
                    if url.scheme() == "https" || url.scheme() == "http" || url.scheme() == "mailto" {
                        let _ = handle.opener().open_url(url.as_str(), None::<&str>);
                    }
                    false
                })
                .build()?;
            if quiet && !updated {
                let _ = window.minimize();
            }

            // the collector: every few seconds, and only while it is switched on
            let (handle_bg, dir_bg, acks_bg) = (app.handle().clone(), data_dir, acks);
            std::thread::spawn(move || {
                let mut col = collector::Collector::new(dir_bg.clone());
                let mut offered: Option<(String, std::time::Instant)> = None;
                let mut offered_names: Option<(String, std::time::Instant)> = None;
                loop {
                    std::thread::sleep(std::time::Duration::from_secs(3));
                    let on = collector::is_on(&dir_bg);
                    if let Ok(mut list) = acks_bg.lock() {
                        for id in list.drain(..) {
                            if let Some(n) = id.strip_prefix("names:") {
                                if offered_names.as_ref().map(|o| o.0 == n).unwrap_or(false) {
                                    col.names_ack(n);
                                    offered_names = None;
                                }
                                continue;
                            }
                            if offered.as_ref().map(|o| o.0 == id).unwrap_or(false) {
                                col.ack(&id);
                                offered = None;
                            }
                        }
                    }
                    let status = if on { col.poll() } else { "off" };
                    let Some(win) = handle_bg.get_webview_window("main") else { continue };
                    if !win.url().map(|u| on_stratiq(&u)).unwrap_or(false) {
                        continue; // only ever talk to the StratIQ page
                    }
                    let state = format!("window.stratiqDesktop&&window.stratiqDesktop.state({{on:{},status:'{}',saved:{}}})", on, status, col.saved);
                    let _ = win.eval(state.as_str());
                    let _ = win.eval(format!("window.stratiqDesktop&&window.stratiqDesktop.startup&&window.stratiqDesktop.startup({})", startup::is_on()).as_str());
                    if let Ok(u) = UPDATE.lock() {
                        let js = format!("window.stratiqDesktop&&window.stratiqDesktop.app&&window.stratiqDesktop.app({{version:'{}',update:'{}',next:'{}'}})", handle_bg.package_info().version, u.0, u.1);
                        let _ = win.eval(js.as_str());
                    }
                    if !on || offered.as_ref().map(|o| o.1.elapsed().as_secs() < 120).unwrap_or(false) {
                        continue; // one saved match at a time; offered again if the page hasn't confirmed it after two minutes
                    }
                    if let Some((id, _)) = offered.take() {
                        col.put_off(&id);
                    }
                    if let Some((id, body, by)) = col.next_unsent() {
                        if let Some(names) = col.names_for(&id) {      // the players' Riot IDs go first, so the page files the match with them
                            let js = format!("window.stratiqDesktop&&window.stratiqDesktop.names&&window.stratiqDesktop.names('{}','{}',false)", id, collector::base64(&names));
                            let _ = win.eval(js.as_str());
                        }
                        let b64 = collector::base64(&body);
                        let total = (b64.len() + 199_999) / 200_000;
                        for (i, part) in b64.as_bytes().chunks(200_000).enumerate() {
                            if !win.url().map(|u| on_stratiq(&u)).unwrap_or(false) {
                                break; // the window moved to another page part-way: stop, and offer again later
                            }
                            let js = format!("window.stratiqDesktop&&window.stratiqDesktop.part('{}',{},{},'{}','{}')", id, i, total, by, std::str::from_utf8(part).unwrap_or(""));
                            let _ = win.eval(js.as_str());
                        }
                        offered = Some((id, std::time::Instant::now()));
                    } else if !offered_names.as_ref().map(|o| o.1.elapsed().as_secs() < 120).unwrap_or(false) {
                        if let Some((id, names)) = col.next_names_unsent() {   // names for a match the site already has
                            let js = format!("window.stratiqDesktop&&window.stratiqDesktop.names&&window.stratiqDesktop.names('{}','{}',true)", id, collector::base64(&names));
                            let _ = win.eval(js.as_str());
                            offered_names = Some((id, std::time::Instant::now()));
                        }
                    }
                }
            });

            // Look for a newer StratIQ app when it opens and every few hours after. Nothing is installed until Update is clicked in Settings.
            let updater_handle = app.handle().clone();
            tauri::async_runtime::spawn(async move {
                loop {
                    run_update(updater_handle.clone(), false).await;
                    tokio_sleep(std::time::Duration::from_secs(4 * 3600)).await;
                }
            });
            Ok(())
        })
        .run(tauri::generate_context!())
        .expect("StratIQ failed to start");
}
