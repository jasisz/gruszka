//! gruszka: a Lean 4 kernel built around Susz.
//!
//!   gruszka FILE [WORKERS]
//!
//! WORKERS defaults to the number of physical cores the process may run on
//! (SMT siblings counted once; `available_parallelism` where unknown); an
//! `.ndjson` file is packed on that many threads too.
//! FILE is a `.susz` file (or a lean4export `.ndjson`, packed in-process).
//! Prints `accepted`, `rejected: <decl>: <why>` or `declined: <why>` and
//! exits 0, 1 or 2.
//!
//!   gruszka --only NAME[,NAME...] FILE.susz [WORKERS]
//!
//! (milestone 26, Pestka's subset check) checks the named declarations,
//! found through the file's INDEX, against the environment of everything
//! before them; prints `checked: NAMES (subset; N earlier declarations
//! admitted unchecked)` (0), `rejected: ...` (1), `declined: ...` (2) or
//! `index invalid: ...` (2), never `accepted`. README, "Checking part of a
//! file".
//!
//! `--progress[=SECS]` (milestone 37), anywhere: a progress line on stderr
//! every SECS seconds (default 10).
//!
//! Kompot (docs/kompot.md of the susz crate, version 1; README, "Checking
//! again with Kompot"),
//! anywhere, `gruszka --help` for one line each. This source is compiled
//! twice (`TRACING` below): a plain run uses the copy without the tracer
//! (nothing recorded, compiled as if Kompot were not there), these options
//! the one with it:
//!
//! `--brew K`: every declaration's reads of other constants' values and
//! hints, and its built-in lookups, are recorded (TRACES; `sig` reads are
//! derived by `susz kompot carry`, section 6.1); after the check, writes a Kompot file with each declaration's
//! outcome and trace. The Susz file (for an ndjson input, packed in memory,
//! none: K is bound to the packed bytes) and the executable are pinned (Kompot
//! rule 1: identity, times, SHA-256) when the run starts, before anything
//! is checked; the checker reads the pinned file, and the pins are
//! verified again before the file is written or a result reported: a file
//! changed during the run writes nothing and declines. With it (and with `--drink`, `--kompot-trap`)
//! each declaration is checked in a session of its own and no fact of
//! another declaration is used; a check that uses one anyway fails the run
//! and writes no file (Kompot section 6, Uncarryable).
//!
//! `--drink K`: K was written by `susz kompot
//! carry` for this Susz file, from a Kompot file this build wrote. The
//! carried declarations (outcome 5) are not checked again but for a random
//! sample (`--kompot-sample N`, default 1% and at least 20; seed printed,
//! `--kompot-seed S`; `--kompot-sample 0` checks none), which is checked
//! with the trap on: a read outside its allow-list ends the run. The
//! allow-lists are derived from this Susz file and K by susz
//! (`susz::allow::Allow`, only when the sample is not empty): a declaration
//! carried by its trace allows its listed reads and its closure, one
//! carried by its static key (untraced) its Merkle closure. The others
//! (outcome 6) are checked in the usual order. Prints `accepted (N
//! checked, M carried from <hash>)`, never `accepted`.
//!
//! `--kompot-trap FILE --only NAME` (experimental, a test of traces): checks
//! NAME alone with reads outside its trace in FILE (bound to this Susz
//! file) made to fail: a part outside it ends the run (exit 3), a constant
//! outside it is invisible. The trace's allow-list is derived as for
//! `--drink`'s sample: its listed reads and its closure (`susz kompot carry
//! S K S FILE` gives a carried file).
//!
//! `GRUSZKA_STACK_MB` (milestone 42): each worker's stack in MiB (default
//! 1024). Recursion that reaches its limit (the stack less a quarter of it,
//! at most 64 MiB) declines the declaration.

mod env;
mod induct;
mod level;
mod nat;
#[cfg(feature = "cnt")]
mod natcnt;
mod quot;
mod tc;

/// Whether this checker records reads, fixed per copy. This source is
/// compiled twice in the one package, as the modules `gruszka::plain`
/// (src/plain.rs: `TRACE` false, `traced!` drops its tokens) and
/// `gruszka::trace` (src/trace.rs: `TRACE` true, `untraced!` drops its),
/// and the binary (src/main.rs) calls one of them: a plain run
/// `plain::run`, --brew, --drink and --kompot-trap `trace::run`. The plain
/// copy is the checker without Kompot, as if it were not there: no test of
/// tracing is left on its paths. Not a generic checker instantiated twice
/// (a helper called from two instances loses the inliner's one-caller
/// bonus: +3.2% instructions on j3syl): two copies, each helper with its
/// own callers, as the two crates of 0.3.0-0.3.2 were.
pub const TRACING: bool = env::KOMPOT;

use std::sync::Mutex;
use std::sync::atomic::{AtomicU8, AtomicU32, Ordering};
use std::time::Instant;
use tc::{Stop, Worker};

const ST_OK: u8 = 1;
const ST_REJECT: u8 = 2;
const ST_DECLINE: u8 = 3;
const ST_CANCEL: u8 = 4;

#[cfg(target_os = "macos")]
fn instr_now() -> u64 {
    // this thread's instructions (thread_selfcounts, as thread_counts): the
    // process-wide proc_pid_rusage summed the other workers in and cost
    // more per call than a small declaration
    thread_counts().0
}
#[cfg(not(target_os = "macos"))]
fn instr_now() -> u64 {
    0
}

/// Maps the file again over its own mapping (same address, same bytes):
/// the pages read so far stop counting as this process's resident memory
/// (the system keeps them in its file cache). Readers in other threads see
/// the same bytes before and after.
#[cfg(unix)]
fn remap(bytes: &[u8], path: &str, pinned: Option<&std::fs::File>) -> bool {
    use std::os::fd::AsRawFd;
    unsafe extern "C" {
        fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    }
    #[cfg(target_os = "macos")]
    const MAP_FIXED: i32 = 0x10;
    #[cfg(not(target_os = "macos"))]
    const MAP_FIXED: i32 = 0x10;
    const PROT_READ: i32 = 1;
    const MAP_SHARED: i32 = 1;
    // Kompot: the pinned file, never the path again (it may name another
    // file by now)
    let opened;
    let f = match pinned {
        Some(f) => f,
        None => {
            let Ok(f) = std::fs::File::open(path) else { return false };
            opened = f;
            &opened
        }
    };
    match f.metadata() {
        Ok(m) if m.len() as usize == bytes.len() => {}
        _ => return false,
    }
    let p = bytes.as_ptr() as *mut u8;
    let r = unsafe { mmap(p, bytes.len(), PROT_READ, MAP_SHARED | MAP_FIXED, f.as_raw_fd(), 0) };
    r == p
}
#[cfg(not(unix))]
fn remap(_bytes: &[u8], _path: &str, _pinned: Option<&std::fs::File>) -> bool {
    false
}

/// Milestone 24: this thread's (instructions, cycles) retired so far
/// (macOS `thread_selfcounts`), and its CPU time in ns; zeros elsewhere.
#[cfg(target_os = "macos")]
fn thread_counts() -> (u64, u64, u64) {
    unsafe extern "C" {
        fn thread_selfcounts(kind: i32, buf: *mut u64, n: usize) -> i32;
        fn clock_gettime_nsec_np(clock: u32) -> u64;
    }
    let mut b = [0u64; 2];
    unsafe {
        thread_selfcounts(1, b.as_mut_ptr(), 16);
        (b[0], b[1], clock_gettime_nsec_np(16))
    }
}
#[cfg(not(target_os = "macos"))]
fn thread_counts() -> (u64, u64, u64) {
    (0, 0, 0)
}

fn finish(code: i32, msg: &str) -> ! {
    println!("{msg}");
    std::process::exit(code)
}

/// Declarations grouped by namespace (see `main`), from the canonical
/// name chains (milestone 24); the order only steers cache reuse, any
/// order is sound.
fn ns_order_fast(env: &env::Env) -> Vec<u32> {
    use susz::canon::Part;
    let nd = env.decl_rows.len();
    let cn = &env.st.canon;
    let src = env.bytes;
    // a component as a key: string bytes, or a number (tagged apart)
    #[derive(Hash, PartialEq, Eq, Clone, Copy)]
    enum K<'a> {
        S(&'a [u8]),
        N(u64),
    }
    let key_of = |c: u32| -> K { match cn.part(src, c) { Part::Str(b) => K::S(b), Part::Num(k) => K::N(k) } };
    let mut groups: rustc_hash::FxHashMap<(K, Option<K>), u32> = Default::default();
    let mut gid: Vec<u32> = Vec::with_capacity(nd);
    let mut chain: Vec<u32> = Vec::new();
    let mut pcs: Vec<K> = Vec::new();
    for d in 0..nd {
        let (first, _) = env.decl_rows[d];
        let raw = env.consts.name(first);
        chain.clear();
        if (raw as usize) < env.st.name_canon.len() {
            let mut x = env.st.name_canon[raw as usize];
            while x != susz::canon::ANON {
                chain.push(x);
                x = cn.pre[x as usize];
            }
        }
        // the dotted form's pieces: string components split at '.' too
        pcs.clear();
        for &c in chain.iter().rev() {
            match key_of(c) {
                K::S(b) => pcs.extend(b.split(|&ch| ch == b'.').map(K::S)),
                k => pcs.push(k),
            }
        }
        if pcs.is_empty() {
            pcs.push(K::S(b"[anonymous]"));
        }
        let mut comps: &[K] = &pcs;
        if comps.len() >= 2 && comps[0] == K::S(b"_private") {
            // `_private.<module>.0.<name>`: the name after the first lone 0
            let rest = &comps[1..];
            let z = (1..rest.len().saturating_sub(1)).find(|&i| matches!(rest[i], K::N(0) | K::S(b"0")));
            comps = match z { Some(i) => &rest[i + 1..], None => rest };
        }
        let ns = if comps.len() > 1 { &comps[..comps.len() - 1] } else { comps };
        let k = match ns.len() {
            0 => (K::S(b""), None),
            1 => (ns[0], None),
            _ => (ns[0], Some(ns[1])),
        };
        let n = groups.len() as u32;
        gid.push(*groups.entry(k).or_insert(n));
    }
    // stable counting sort by group (groups in order of first appearance)
    let ng = groups.len();
    let mut start = vec![0u32; ng + 1];
    for &g in &gid {
        start[g as usize + 1] += 1;
    }
    for i in 0..ng {
        start[i + 1] += start[i];
    }
    let mut out = vec![0u32; nd];
    for (d, &g) in gid.iter().enumerate() {
        out[start[g as usize] as usize] = d as u32;
        start[g as usize] += 1;
    }
    out
}

/// Milestone 26: the names after `--only`, split at commas, empty ones
/// dropped; `None` without the flag, no names when it ends the arguments
/// (Pestka's `onlyOf`).
fn only_of(args: &[String]) -> Option<Vec<String>> {
    let i = args.iter().position(|a| a == "--only")?;
    Some(match args.get(i + 1) {
        None => Vec::new(),
        Some(n) => n.split(',').filter(|s| !s.is_empty()).map(String::from).collect(),
    })
}

/// The arguments without `--only` and the names after it (Pestka's
/// `withoutOnly`).
fn without_only(args: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--only" {
            i += 2;
        } else {
            out.push(args[i].clone());
            i += 1;
        }
    }
    out
}

/// Milestone 26: what a subset check asks for, found in INDEX (decoded
/// whole and checked by the susz crate: sizes, front coding, strictly
/// increasing keys, declarations in range). `Foo.*` asks for every name
/// under `Foo` (a longer key starting with Foo's: components delimit
/// themselves). The targets in increasing order, and what MAIN is to be
/// held to; Err is the verdict line and exit code.
fn plan_of(bytes: &[u8], path: &str, names: &[String]) -> Result<(env::Part, Vec<u32>), (i32, String)> {
    let file = susz::read::File::open(bytes).map_err(|f| {
        if f.class.declines() { (2, format!("declined: {f}")) } else { (1, format!("rejected: {f}")) }
    })?;
    let at = file.section(susz::format::SEC_INDEX).map_or(0, |s| s.offset);
    let ix = match susz::index::parse(&file) {
        Ok(ix) => ix,
        Err(susz::index::IndexError::Absent) => {
            return Err((2, format!("declined: {path} has no INDEX section, which checking part of a file needs: pack it again with susz 0.7 or later, which always writes INDEX")))
        }
        Err(susz::index::IndexError::Invalid(m)) => return Err((2, format!("index invalid: INDEX @ {at}: {m}"))),
        Err(e) => return Err((2, format!("index invalid: INDEX @ {at}: {e}"))),
    };
    // (text, key, under)
    let asks: Vec<(&str, Vec<u8>, bool)> = names
        .iter()
        .map(|n| match n.strip_suffix(".*") {
            Some(p) => (n.as_str(), susz::index::key_of_dotted(p), true),
            None => (n.as_str(), susz::index::key_of_dotted(n), false),
        })
        .collect();
    let mut hit = vec![false; asks.len()];
    let mut by_decl: rustc_hash::FxHashMap<u32, Vec<Vec<u8>>> = Default::default();
    let _ = ix.try_for_each(|k, d| -> Result<(), ()> {
        let mut any = false;
        for (j, (_, key, under)) in asks.iter().enumerate() {
            let yes = if *under { k.len() > key.len() && k.starts_with(key) } else { k == key.as_slice() };
            if yes {
                hit[j] = true;
                any = true;
            }
        }
        if any {
            by_decl.entry(d).or_default().push(k.to_vec());
        }
        Ok(())
    });
    let miss: Vec<&str> = asks.iter().zip(&hit).filter(|(_, h)| !**h).map(|(a, _)| a.0).collect();
    if !miss.is_empty() {
        return Err((2, format!("declined: not found: {}: the file's INDEX declares no such name", miss.join(", "))));
    }
    let mut targets: Vec<u32> = by_decl.keys().copied().collect();
    targets.sort_unstable();
    let up_to = targets.last().map_or(0, |&t| t + 1);
    let marks = by_decl.into_iter().map(|(d, keys)| (d, (ix.entries[d as usize], keys))).collect();
    Ok((env::Part { up_to, marks, index_at: at }, targets))
}

/// Unsafe or partial: Gruszka keeps it out of the logical environment.
fn unsafe_or_partial(c: &env::ConstInfo) -> bool {
    match &c.kind {
        env::CKind::Defn { safety, .. } => *safety != 0,
        _ => c.is_unsafe(),
    }
}

/// Milestone 37: `--progress[=SECS]` anywhere in the arguments: a progress
/// line on stderr every SECS seconds (default 10); None when absent.
fn progress_of(args: &[String]) -> (Option<u64>, Vec<String>) {
    let mut every = None;
    let mut rest = Vec::new();
    for a in args {
        if a == "--progress" {
            every = Some(10);
        } else if let Some(v) = a.strip_prefix("--progress=") {
            match v.parse::<u64>() {
                Ok(n) if n > 0 => every = Some(n),
                _ => {
                    eprintln!("--progress=SECS: SECS is a whole number of seconds, at least 1");
                    std::process::exit(2);
                }
            }
        } else {
            rest.push(a.clone());
        }
    }
    (every, rest)
}

/// `FLAG VALUE` anywhere in the arguments; None when absent.
fn flag_of(args: Vec<String>, flag: &str) -> (Option<String>, Vec<String>) {
    let Some(i) = args.iter().position(|a| a == flag) else { return (None, args) };
    let Some(f) = args.get(i + 1).cloned() else {
        eprintln!("{flag} VALUE: VALUE is missing");
        std::process::exit(2);
    };
    let mut rest = args;
    rest.drain(i..i + 2);
    (Some(f), rest)
}

/// With the `allow-check` feature (tests only, not in a normal build):
/// when this variable is set, `--drink` also derives every carried
/// declaration's allow-list from the load's terms and from the file
/// (susz's `FileSource`), and declines on any mismatch.
const ALLOW_CHECK: &str = "GRUSZKA_KOMPOT_ALLOW_CHECK";

/// Kompot's PRODUCER `settings`: what may change what Gruszka reads or
/// decides, as text, one `key=value` per line: the build's cargo features
/// and debug assertions, then every SK_*, GRUSZKA_* and SUSZ_* environment
/// variable set, sorted. A superset: some of them only print diagnostics,
/// which costs nothing but a mismatch when settings are compared.
/// `ALLOW_CHECK` is left out: it changes no verdict and no trace.
fn kompot_settings() -> Vec<u8> {
    let mut feats = Vec::new();
    for (on, f) in [
        (cfg!(feature = "knobs"), "knobs"),
        (cfg!(feature = "cnt"), "cnt"),
        (cfg!(feature = "mimalloc"), "mimalloc"),
        (cfg!(debug_assertions), "debug-assertions"),
    ] {
        if on {
            feats.push(f);
        }
    }
    let mut vars: Vec<(String, String)> = std::env::vars_os()
        .map(|(k, v)| (k.to_string_lossy().into_owned(), v.to_string_lossy().into_owned()))
        .filter(|(k, _)| ["SK_", "GRUSZKA_", "SUSZ_"].iter().any(|p| k.starts_with(p)))
        // a cross-check of the allow-lists only, which changes no verdict
        // and no trace: a K brewed without it is drunk with it
        .filter(|(k, _)| k != ALLOW_CHECK)
        .collect();
    vars.sort();
    let mut s = format!("features={}\n", feats.join(","));
    for (k, v) in vars {
        s.push_str(&format!("{k}={v}\n"));
    }
    s.into_bytes()
}

/// Kompot's PRODUCER for this build and run.
/// `build`: the SHA-256 of the executable pinned when the run started.
fn kompot_producer(workers: usize, build: susz::kompot::Hash) -> susz::kompot::Producer {
    use susz::kompot::{self, Producer};
    Producer {
        kernel: "gruszka".into(),
        version: env!("CARGO_PKG_VERSION").into(),
        build,
        settings: kompot_settings(),
        workers: workers as u64,
        // Gruszka records its built-in lookups per declaration (Kompot 3.1)
        implicit_builtins: false,
        builtins: env::BUILTINS.iter().map(|n| kompot::name(n)).collect(),
    }
}

/// Kompot rule 1: what a run with Kompot binds, pinned when it starts.
struct Pins {
    exe: susz::kompot::Pin,
    /// The Susz file; none for an ndjson input, whose packed bytes are this
    /// process's own memory.
    susz: Option<&'static susz::kompot::Pin>,
    /// The SHA-256 of the Susz bytes checked: the pin's, or the packed
    /// bytes'.
    sha: susz::kompot::Hash,
}

impl Pins {
    /// Both pins verified: the executable and the Susz file are still what
    /// they were when the run started.
    fn verify(&self) -> Result<(), String> {
        self.exe.verify()?;
        if let Some(p) = &self.susz {
            p.verify()?;
        }
        Ok(())
    }
}

/// What `--drink` brings to the check: the carried file, per
/// declaration whether it is carried, and the sample checked with the trap,
/// with each sampled declaration's allow-list (sorted by declaration).
struct KIn {
    k: susz::kompot::Kompot,
    carried: Vec<bool>,
    sample: Vec<bool>,
    allow: Vec<(u32, Vec<u64>)>,
}

/// The names of the records of the loaded file's declarations, from the
/// terms the load built (`susz::allow::Source`): the trap's allow-lists
/// are derived without reading MAIN again, walking only the declarations
/// the sample reaches. `susz::parts::Terms::walk` is the reference.
struct EnvSource<'e, 'f> {
    env: &'e env::Env<'f>,
}

impl EnvSource<'_, '_> {
    /// The declaration declaring raw name id `n` (`UNDECLARED`: none).
    fn decl_of_name(&self, n: u32) -> u32 {
        let r = self.env.row_of_name.get(n as usize).copied().unwrap_or(env::NONE);
        if r == env::NONE { susz::parts::UNDECLARED } else { self.env.consts.decl(r) }
    }
}

impl susz::allow::Source for EnvSource<'_, '_> {
    fn decls(&self) -> usize {
        self.env.decl_rows.len()
    }
    fn consts(&self) -> u32 {
        self.env.consts.len() as u32
    }
    fn decl_consts(&self, d: u32) -> std::ops::Range<u32> {
        let (f, n) = self.env.decl_rows[d as usize];
        f..f + n
    }
    fn decl_of(&self, c: u32) -> u32 {
        self.env.consts.decl(c)
    }
    fn kind(&self, d: u32) -> u8 {
        match self.env.consts.untraced(self.env.decl_rows[d as usize].0).kind {
            env::CKind::Opaque { .. } => 3,
            env::CKind::Quot { .. } => 4,
            _ => 0,
        }
    }
    fn declaring(&self, name: &[&str]) -> Option<u32> {
        susz::parts::declaring(self.env.bytes, &self.env.st, name)
    }
    fn names(&self, d: u32, value: bool, out: &mut Vec<u32>) -> Result<u8, String> {
        use env::CKind;
        let e = self.env;
        let (f, n) = e.decl_rows[d as usize];
        let mut stack: Vec<u32> = Vec::new();
        let mut lit = 0u8;
        out.clear();
        for r in f..f + n {
            let c = e.consts.untraced(r);
            if !value {
                stack.push(c.ty);
                match c.kind {
                    CKind::Induct { ref all, ref ctors, .. } => {
                        out.extend(all.iter().chain(ctors.iter()).map(|&x| self.decl_of_name(x)))
                    }
                    CKind::Ctor { induct, .. } => out.push(self.decl_of_name(induct)),
                    CKind::Rec { ref all, ref rules, .. } => {
                        out.extend(all.iter().map(|&x| self.decl_of_name(x)));
                        // rules held out of the row are its own record too
                        for &(cn, _, rhs) in e.rec_rules_held_own(r).unwrap_or(&rules[..]).iter() {
                            out.push(self.decl_of_name(cn));
                            stack.push(rhs);
                        }
                    }
                    _ => {}
                }
                continue;
            }
            match c.kind {
                CKind::Defn { value, .. } | CKind::Opaque { value, .. } => stack.push(value.peek()),
                CKind::Thm { value } => match value.peek() {
                    env::ThmVal::Main(v) => stack.push(v),
                    env::ThmVal::Block(bi) => {
                        let mut names = Vec::new();
                        lit |= susz::parts::block_refs(e.bytes, &e.st, e.blocks[bi as usize], |x| names.push(x), |i| stack.push(i))
                            .map_err(|f| f.to_string())?;
                        out.extend(names.into_iter().map(|x| self.decl_of_name(x)));
                    }
                },
                _ => {}
            }
        }
        let nodes = e.main.n();
        let mut seen: std::collections::HashSet<u32, susz::parts::BuildFx> = Default::default();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            let x = nodes[t as usize];
            let side = (x.u & !env::U_SIDE) as usize;
            match x.kind {
                env::CONST => out.push(self.decl_of_name(x.a)),
                env::PROJ => {
                    out.push(self.decl_of_name(e.side.projs[side]));
                    stack.push(x.a);
                }
                env::APP => {
                    stack.push(x.a);
                    stack.push(x.b);
                }
                k if env::is_lam(k) || env::is_pi(k) => {
                    stack.push(x.a);
                    stack.push(x.b);
                }
                env::LET => {
                    stack.push(x.a);
                    stack.push(x.b);
                    stack.push(e.side.lets[side].1);
                }
                env::NAT => lit |= susz::parts::LIT_NAT_SIG,
                env::STR => lit |= susz::parts::LIT_STR_SIG,
                _ => {}
            }
        }
        out.sort_unstable();
        out.dedup();
        Ok(lit)
    }
}

/// The trap's allow-lists of declarations `ds` of the loaded file, whose
/// Kompot file is `k` (`susz::allow`: the listed reads and the closure, or
/// the Merkle closure of one carried by its static key), from the load's
/// terms (`EnvSource`). Empty `ds`: nothing is derived.
fn allow_lists(env: &env::Env, k: &susz::kompot::Kompot, ds: &[u32], workers: usize) -> Vec<Vec<u64>> {
    if ds.is_empty() {
        return Vec::new();
    }
    let t = Instant::now();
    let src = EnvSource { env };
    let (r, walked) = susz::allow::allow_lists(&src, k, ds, workers)
        .unwrap_or_else(|e| finish(2, &format!("declined: kompot: the trap's allow-lists: {e}")));
    eprintln!(
        "kompot: allow-lists of {} declarations derived in {:.2} s ({} reads; {walked} sigs and values of {} declarations walked)",
        ds.len(),
        t.elapsed().as_secs_f64(),
        r.iter().map(|x| x.len()).sum::<usize>(),
        env.decl_rows.len()
    );
    // `allow-check` (tests): every carried declaration's allow-list from
    // the load's terms against the one from the file
    #[cfg(feature = "allow-check")]
    if std::env::var_os(ALLOW_CHECK).is_some() {
        let all: Vec<u32> = (0..k.outcomes.len() as u32)
            .filter(|&d| k.outcomes[d as usize] == susz::kompot::Outcome::Carried)
            .collect();
        let fs = susz::allow::FileSource::new(env.bytes).unwrap_or_else(|e| finish(2, &format!("declined: {e}")));
        let (a, _) = susz::allow::allow_lists(&src, k, &all, workers).unwrap_or_else(|e| finish(2, &e));
        let (b, _) = susz::allow::allow_lists(&fs, k, &all, workers).unwrap_or_else(|e| finish(2, &e));
        let bad: Vec<u32> = all.iter().zip(a.iter().zip(&b)).filter(|(_, (x, y))| x != y).map(|(&d, _)| d).collect();
        eprintln!(
            "kompot: allow check: {} carried declarations, {} reads, {} mismatches{}",
            all.len(),
            a.iter().map(|x| x.len()).sum::<usize>(),
            bad.len(),
            bad.first().map_or(String::new(), |d| format!(" (first: declaration {d})"))
        );
        if !bad.is_empty() {
            finish(2, &format!("declined: kompot: allow check: {} mismatches", bad.len()));
        }
    }
    r
}

/// Writes the Kompot file after the check: the outcome per declaration as
/// `status` holds it (the codes are Kompot's: 0 not checked, 1 accepted,
/// 2 rejected, 3 declined, 4 cancelled; 5 for what `--drink` carried and
/// did not sample), and its trace.
fn write_kompot(
    out: &str,
    bytes: &[u8],
    pins: &Pins,
    env: &env::Env,
    workers: usize,
    status: &[AtomicU8],
    traces: &[Mutex<Option<env::Trace>>],
    kin: Option<&KIn>,
) -> Result<(), String> {
    use susz::kompot::{self, Binding, Counts, Kompot, Outcome};
    // rule 1: `run` verified the pins just before
    let sha = pins.sha;
    let producer = kompot_producer(workers, pins.exe.sha256);
    let names = susz::read::File::open(bytes).map_err(|e| e.to_string())?.counts[0];
    let carried_from = kin.map_or([0; 32], |ki| ki.k.binding.carried_from);
    let traces: Vec<kompot::Trace> = traces
        .iter()
        .enumerate()
        .map(|(d, t)| {
            if let Some(ki) = kin {
                if ki.carried[d] && !ki.sample[d] {
                    return ki.k.traces[d].clone();
                }
            }
            match t.lock().unwrap().take() {
                Some(t) => kompot::Trace { uncarryable: t.uncarryable, recheck: false, untraced: false, reads: t.reads, absent: t.absent },
                None => kompot::Trace::default(),
            }
        })
        .collect();
    // Kompot 0, section 6: every declaration was checked on its own, so an
    // accepted one with the flag set means a guard was missed: no file
    for (d, t) in traces.iter().enumerate() {
        if t.uncarryable && status[d].load(Ordering::Relaxed) == ST_OK && !kin.is_some_and(|ki| ki.carried[d] && !ki.sample[d]) {
            return Err(format!(
                "{} is accepted and uncarryable: it used work of another declaration under --brew; {out} not written",
                env.name_str(env.consts.name(env.decl_rows[d].0))
            ));
        }
    }
    let k = Kompot {
        binding: Binding { susz_sha256: sha, carried_from },
        producer,
        counts: Counts { consts: env.consts.len() as u32, decls: env.decl_rows.len() as u32, names },
        outcomes: status
            .iter()
            .enumerate()
            .map(|(d, s)| match kin {
                Some(ki) if ki.carried[d] && !ki.sample[d] => Outcome::Carried,
                _ => Outcome::from_byte(s.load(Ordering::Relaxed)).unwrap_or(Outcome::NotChecked),
            })
            .collect(),
        traces,
    };
    let b = k.to_bytes();
    std::fs::write(out, &b).map_err(|e| format!("cannot write {out}: {e}"))?;
    eprintln!(
        "kompot: {out}: {} bytes",
        b.len()
    );
    Ok(())
}

/// This process's resident memory now, in bytes (0 where unknown).
fn rss_now() -> u64 {
    #[cfg(target_os = "macos")]
    {
        // proc_pid_rusage: ri_phys_footprint, as `time -l` reports it
        unsafe extern "C" {
            fn proc_pid_rusage(pid: i32, flavor: i32, buf: *mut u64) -> i32;
        }
        let mut b = [0u64; 64];
        // RUSAGE_INFO_V0: ri_phys_footprint is the 9th u64 (after the uuid)
        if unsafe { proc_pid_rusage(std::process::id() as i32, 0, b.as_mut_ptr()) } == 0 {
            return b[9];
        }
        0
    }
    #[cfg(target_os = "linux")]
    {
        std::fs::read_to_string("/proc/self/statm")
            .ok()
            .and_then(|s| s.split_whitespace().nth(1).and_then(|x| x.parse::<u64>().ok()))
            .map_or(0, |p| p * 4096)
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        0
    }
}

const HELP: &str = "\
usage: gruszka [OPTIONS] FILE [WORKERS]
       gruszka --only NAME[,NAME...] FILE.susz [WORKERS]
  --only NAME[,..]    check the named declarations only (prints `checked`, never `accepted`)
  --progress[=SECS]   a progress line on stderr every SECS seconds (default 10)
  --brew K    write a Kompot file K: what this check read, so the next one can skip what did not change
  --drink K   skip declarations K carried from an earlier check by this build (see `susz kompot carry`); the result says how many
  --kompot-sample N   with --drink, how many carried declarations to check anyway (default 1%, at least 20; 0 for none)
  --kompot-seed S     with --drink, the seed that picks the sample (default: from the clock; the seed used is printed)
  --kompot-trap K --only NAME   a test of Kompot traces: check NAME with reads outside its trace in K made to fail
  --help      this help";

pub fn run() {
    if std::env::args().skip(1).any(|a| a == "--help" || a == "-h") {
        println!("{HELP}");
        std::process::exit(0);
    }
    // Kompot rule 1: the executable pinned before anything is read or
    // checked (only the tracing crate runs Kompot)
    let exe_pin: Option<susz::kompot::Pin> = if TRACING {
        match susz::kompot::pin_executable() {
            Ok(p) => Some(p),
            Err(e) => finish(2, &format!("declined: kompot: cannot pin the executable: {e}")),
        }
    } else {
        None
    };
    let (kompot_out, args) = flag_of(std::env::args().collect(), "--brew");
    let (kompot_in, args) = flag_of(args, "--drink");
    let (kompot_trap, args) = flag_of(args, "--kompot-trap");
    let (kompot_sample, args) = flag_of(args, "--kompot-sample");
    let (kompot_seed, args) = flag_of(args, "--kompot-seed");
    let (progress, args) = progress_of(&args);
    // milestone 26: `--only NAME[,NAME...]` anywhere, as Pestka takes it
    let only_names: Option<Vec<String>> = only_of(&args[1..]);
    let args: Vec<String> = match &only_names {
        Some(_) => std::iter::once(args[0].clone()).chain(without_only(&args[1..])).collect(),
        None => args,
    };
    if only_names.is_some() && !(2..=3).contains(&args.len()) {
        finish(2, "declined: usage: gruszka --only NAME[,NAME...] FILE.susz [WORKERS]; NAME may be Foo.* for every name under Foo");
    }
    if args.len() < 2 {
        eprintln!("usage: gruszka [--progress[=SECS]] [--brew K] [--drink K] FILE [WORKERS] | gruszka --only NAME[,NAME...] FILE.susz [WORKERS] | gruszka --help");
        std::process::exit(2);
    }
    let path = &args[1];
    if only_names.as_ref().is_some_and(|n| n.is_empty()) {
        finish(2, "declined: --only needs at least one name");
    }
    // milestone 24 (owner's decision): all cores by default; an explicit
    // WORKERS argument wins
    let workers: usize = args
        .get(2)
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(default_workers)
        .max(1);
    // SK_DECL_INSTR=1: per declaration, this thread's instructions retired
    // and nanoseconds, on stderr:
    // DI<TAB>index<TAB>name<TAB>instructions<TAB>ns<TAB>counters
    let decl_instr = std::env::var("SK_DECL_INSTR").is_ok();
    let mut mapped = false;
    const NOT_SUSZ: &str =
        "declined: --only checks part of a Susz file, by its INDEX: pack the export first (susz pack FILE.ndjson FILE.susz)";
    if only_names.is_some() && (kompot_out.is_some() || kompot_in.is_some()) {
        finish(2, "declined: --brew and --drink take a full check, not --only");
    }
    // Kompot: the checker records reads (every declaration on its own) only
    // for these. src/main.rs chose the copy from the same options; from
    // here on tracing is the copy's constant (`TRACING`)
    if (kompot_out.is_some() || kompot_in.is_some() || kompot_trap.is_some()) != TRACING {
        finish(2, "declined: this copy of the checker does not trace (gruszka::plain); run the gruszka binary");
    }
    let trace_on = TRACING;
    if kompot_trap.is_some() && only_names.as_ref().is_none_or(|n| n.len() != 1) {
        finish(2, "declined: --kompot-trap FILE checks one declaration: --only NAME");
    }
    if only_names.is_some() && path.ends_with(".ndjson") {
        finish(2, NOT_SUSZ);
    }
    // Kompot rule 1: the Susz file pinned before it is mapped; the mapping is
    // of the pinned file
    let susz_pin: Option<&'static susz::kompot::Pin> = if TRACING && !path.ends_with(".ndjson") {
        match susz::kompot::Pin::open(path) {
            Ok(p) => Some(Box::leak(Box::new(p))),
            Err(e) => finish(2, &format!("declined: kompot: cannot pin {path}: {e}")),
        }
    } else {
        None
    };
    let bytes: &'static [u8] = if path.ends_with(".ndjson") {
        // A small export fits in a single read buffer in susz 0.7.
        // Splitting it across parser threads only adds startup work.
        let threads = if workers > 1 && std::fs::metadata(path).is_ok_and(|m| m.is_file() && m.len() <= 512 << 10) {
            1
        } else {
            workers
        };
        let opts = susz::pack::Options { threads };
        match susz::pack::pack_to_vec(path, &opts) {
            Ok((v, _)) => Box::leak(v.into_boxed_slice()),
            Err(e) => match e.fault {
                susz::pack::Fault::Invalid => finish(1, &format!("rejected: not a valid export: {}", e.msg)),
                susz::pack::Fault::Cannot => finish(2, &format!("declined: cannot pack: {}", e.msg)),
            },
        }
    } else {
        let m = match susz_pin {
            // SAFETY: as open_mmap; a change shows in the pin at the end
            Some(p) => unsafe { p.map() },
            None => unsafe { susz::open_mmap(path) },
        };
        match m {
            Ok(m) => {
                let m: &'static susz::Mapped = Box::leak(Box::new(m));
                mapped = m.is_mapped();
                m
            }
            Err(e) => finish(2, &format!("declined: cannot open {path}: {e}")),
        }
    };
    env::LOAD_THREADS.store(workers, Ordering::Relaxed);
    // milestone 26: a subset check finds its targets in INDEX first
    let part: Option<(env::Part, Vec<u32>)> = only_names.as_ref().map(|names| {
        if !bytes.starts_with(&susz::format::MAGIC) {
            finish(2, NOT_SUSZ);
        }
        match plan_of(bytes, path, names) {
            Ok(p) => p,
            Err((code, m)) => finish(code, &m),
        }
    });
    let env = match env::load_part(bytes, part.as_ref().map(|p| &p.0)) {
        Ok(e) => e,
        Err(env::LoadError::Reject(m)) => finish(1, &format!("rejected: {m}")),
        Err(env::LoadError::Decline(m)) => finish(2, &format!("declined: {m}")),
        Err(env::LoadError::IndexInvalid(m)) => finish(2, &format!("index invalid: {m}")),
    };
    let env: &'static env::Env<'static> = Box::leak(Box::new(env));
    // milestone 18: block arenas after MAIN in the term range, two per worker
    // (milestone 35: and the two overflow arenas before them; fewer workers
    // when their arenas do not fit)
    let workers = match env::region().layout(env.main.len(), workers) {
        Ok(w) => {
            if w < workers {
                eprintln!("note: {w} workers (the block arenas of {workers} do not fit)");
            }
            w
        }
        Err(m) => finish(2, &format!("declined: {m}")),
    };
    // the MAIN pages were copied into columns: let them go
    let remap_on = mapped;
    let pinned_file: Option<&'static std::fs::File> = susz_pin.map(|p| p.file());
    if remap_on && !remap(bytes, path, pinned_file) {
        eprintln!("note: could not map the file again");
    }
    let nd = env.decl_rows.len();
    // Kompot rule 1: the pins of this run, and the SHA-256 of the bytes
    // checked (the pinned file's, or an ndjson input's packed bytes)
    let pins: Option<Pins> = exe_pin.map(|exe| Pins {
        exe,
        susz: susz_pin,
        sha: susz_pin.map_or_else(|| susz::kompot::sha256(bytes), |p| p.sha256),
    });
    // Kompot: a file read for the trap or for carried outcomes, bound to
    // this Susz file by its SHA-256 (rule 1)
    let read_bound = |f: &str| -> susz::kompot::Kompot {
        let kb = std::fs::read(f).unwrap_or_else(|e| finish(2, &format!("declined: cannot read {f}: {e}")));
        let k = susz::kompot::Kompot::read(&kb).unwrap_or_else(|e| finish(2, &format!("declined: {f}: {e}")));
        if let Err(e) = k.check_sha256(&pins.as_ref().expect("tracing").sha) {
            finish(2, &format!("declined: {f}: {e}"));
        }
        // all three counts before any index into OUTCOMES or TRACES
        let names = susz::read::File::open(bytes).map_or(u32::MAX, |r| r.counts[0]);
        if k.counts.consts as usize != env.consts.len() || k.counts.decls as usize != nd || k.counts.names != names {
            finish(2, &format!("declined: {f}: bound to another Susz file (counts)"));
        }
        if k.outcomes.len() != nd || k.traces.len() != nd {
            finish(2, &format!("declined: {f}: OUTCOMES or TRACES of another length"));
        }
        k
    };
    let trap_k: Option<(u32, Vec<u64>)> = kompot_trap.as_ref().map(|f| {
        let k = read_bound(f);
        let t = part.as_ref().unwrap().1[0];
        let tr = &k.traces[t as usize];
        let o = k.outcomes[t as usize];
        eprintln!(
            "kompot trap: {} ({}, {} reads{}): reads outside the trace fail",
            env.name_str(env.consts.name(env.decl_rows[t as usize].0)),
            o.name(),
            tr.reads.len(),
            if tr.uncarryable { ", uncarryable" } else { "" }
        );
        let allow = allow_lists(&env, &k, &[t], workers).pop().unwrap();
        (t, allow)
    });
    let kin: Option<KIn> = kompot_in.as_ref().map(|f| {
        let k = read_bound(f);
        if k.binding.carried_from == [0; 32] {
            finish(2, &format!("declined: {f} was not written by `susz kompot carry`"));
        }
        let me = kompot_producer(workers, pins.as_ref().expect("tracing").exe.sha256);
        let p = &k.producer;
        let mut diff = Vec::new();
        if p.kernel != me.kernel || p.build != me.build {
            diff.push("build");
        }
        if p.settings != me.settings {
            diff.push("settings");
        }
        if p.implicit_builtins != me.implicit_builtins {
            diff.push("flags");
        }
        if p.builtins != me.builtins {
            diff.push("builtins");
        }
        if !diff.is_empty() {
            finish(2, &format!("declined: {f}: written by another build or with other settings ({})", diff.join(", ")));
        }
        let carried: Vec<bool> = k.outcomes.iter().map(|&o| o == susz::kompot::Outcome::Carried).collect();
        let nc = carried.iter().filter(|&&c| c).count();
        let want = match kompot_sample.as_deref() {
            Some(n) => n.parse::<usize>().unwrap_or_else(|_| finish(2, "declined: --kompot-sample N: a whole number")),
            None => (nc / 100).max(20),
        }
        .min(nc);
        let seed: u64 = match kompot_seed.as_deref() {
            Some(x) => x.parse().unwrap_or_else(|_| finish(2, "declined: --kompot-seed S: a whole number")),
            None => std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |d| d.as_nanos() as u64) | 1,
        };
        // a partial Fisher-Yates over the carried declarations (xorshift)
        let mut x = seed;
        let mut rnd = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        let mut pool: Vec<u32> = (0..nd as u32).filter(|&d| carried[d as usize]).collect();
        let mut sample = vec![false; nd];
        for i in 0..want {
            let j = i + (rnd() % (pool.len() - i) as u64) as usize;
            pool.swap(i, j);
            sample[pool[i] as usize] = true;
        }
        let ds: Vec<u32> = (0..nd as u32).filter(|&d| sample[d as usize]).collect();
        let allow: Vec<(u32, Vec<u64>)> = ds.iter().copied().zip(allow_lists(&env, &k, &ds, workers)).collect();
        let by_key = (0..nd).filter(|&d| carried[d] && k.traces[d].untraced).count();
        let by_key_sampled = (0..nd).filter(|&d| sample[d] && k.traces[d].untraced).count();
        eprintln!(
            "kompot: {f}: {nc} of {nd} declarations carried from {} ({} by trace, {by_key} by static key); a sample of {want} checked with the trap ({by_key_sampled} carried by static key, trapped by their Merkle closure; seed {seed})",
            susz::digest::hex(&k.binding.carried_from),
            nc - by_key
        );
        KIn { k, carried, sample, allow }
    });
    // a trap that fires in the sample exits at once: no file from an earlier
    // run may stay at the output path looking like this run's
    // (nor when a shared-work guard fails the run)
    if let Some(out) = &kompot_out {
        let _ = std::fs::remove_file(out);
    }
    // traces, per declaration, of its check
    let traces: Vec<Mutex<Option<env::Trace>>> = if trace_on { (0..nd).map(|_| Mutex::new(None)).collect() } else { Vec::new() };
    tc::set_workers(workers);
    let shared: &'static tc::Shared = Box::leak(Box::new(tc::Shared::new(env.main.len(), env.consts.len())));
    let first_fail: &'static AtomicU32 = Box::leak(Box::new(AtomicU32::new(u32::MAX)));
    let status: Vec<AtomicU8> = (0..nd).map(|_| AtomicU8::new(0)).collect();
    let msgs: Mutex<Vec<(u32, String)>> = Mutex::new(Vec::new());
    // the order declarations are handed out in: by default grouped by
    // namespace (first two components of the namespace; a declaration goes
    // with the names under it), groups in order of first appearance, file
    // order inside a group (milestone 16; SK_ORDER=ns names it too); with
    // SK_ORDER=file in file order. The kept caches are stamped with
    // declaration indices, so any order is sound.
    let order: Vec<u32> = match std::env::var("SK_ORDER").as_deref() {
        Ok("file") => (0..nd as u32).collect(),
        Ok("ns") | Err(_) => ns_order_fast(env),
        Ok(o) => { eprintln!("SK_ORDER={o}: expected file or ns"); std::process::exit(2) }
    };
    // milestone 26: a subset check checks the targets, and before the last
    // of them the inductive blocks and the quotient package (reduction
    // relies on the rules they add). Every other declaration read is
    // admitted as stated (type and value unchecked, a theorem's proof not
    // decoded unless a check unfolds it); unsafe and partial ones are
    // skipped. Universe parameters must still be distinct; names are new
    // by the reader.
    let mut unchecked = 0usize;
    let order: Vec<u32> = match &part {
        None => order,
        Some((_, targets)) => {
            println!("subset: {} declarations asked for; the first {nd} declarations of the file read", targets.len());
            for &t in targets {
                let c = &env.consts.untraced(env.decl_rows[t as usize].0);
                if unsafe_or_partial(c) {
                    finish(2, &format!("declined: {} is unsafe or partial, which Gruszka does not check", env.name_str(c.name)));
                }
            }
            let mut sel = vec![false; nd];
            for &t in targets {
                sel[t as usize] = true;
            }
            for d in 0..nd {
                if sel[d] {
                    continue;
                }
                let c = &env.consts.untraced(env.decl_rows[d].0);
                let skipped = unsafe_or_partial(c);
                if !skipped && matches!(c.kind, env::CKind::Quot { .. } | env::CKind::Induct { .. }) {
                    sel[d] = true;
                    continue;
                }
                // admitted (counted) or skipped (unsafe, partial: not counted)
                unchecked += !skipped as usize;
                if env.decl_dup_params[d] {
                    status[d].store(ST_REJECT, Ordering::Relaxed);
                    msgs.lock().unwrap().push((d as u32, "universe parameters named twice".into()));
                    first_fail.fetch_min(d as u32, Ordering::Relaxed);
                } else {
                    status[d].store(ST_OK, Ordering::Relaxed);
                }
            }
            order.into_iter().filter(|&d| sel[d as usize]).collect()
        }
    };
    // Kompot: the trap checks its one declaration; carried outcomes leave
    // out the carried declarations but the sample, the rest in the usual
    // order
    let order: Vec<u32> = if let Some((t, _)) = &trap_k {
        // the blocks --only checks before its target are admitted here
        for d in order {
            if d != *t {
                status[d as usize].store(ST_OK, Ordering::Relaxed);
            }
        }
        vec![*t]
    } else if let Some(ki) = &kin {
        let mut todo: Vec<u32> = Vec::new();
        for d in order {
            let du = d as usize;
            if ki.carried[du] && !ki.sample[du] {
                status[du].store(ST_OK, Ordering::Relaxed);
            } else {
                todo.push(d);
            }
        }
        todo
    } else {
        order
    };
    let no = order.len();
    // Keep the configured worker count for Kompot's producer settings,
    // but only start workers with a nonempty initial partition.
    let active = workers.min(no.max(1));
    const CHUNK: usize = 32;
    // milestone 24: each worker starts on its own contiguous part of the
    // order and takes chunks from its front; a worker whose part is empty
    // takes the back half of the largest part left (neighbours in namespace
    // order share lemmas: mathlib w8 -5% instructions against chunks dealt
    // round robin)
    let parts: Mutex<Vec<(usize, usize)>> =
        Mutex::new((0..active).map(|i| (no * i / active, no * (i + 1) / active)).collect());
    let take = |wi: usize| -> Option<(usize, usize)> {
        let mut p = parts.lock().unwrap();
        if p[wi].0 >= p[wi].1 {
            let (mut best, mut len) = (usize::MAX, 0);
            for (i, &(lo, hi)) in p.iter().enumerate() {
                if hi - lo > len {
                    (best, len) = (i, hi - lo);
                }
            }
            if best == usize::MAX {
                return None;
            }
            let (lo, hi) = p[best];
            let mid = if len <= CHUNK { lo } else { lo + len / 2 };
            p[best].1 = mid;
            p[wi] = (mid, hi);
        }
        let (lo, hi) = p[wi];
        let e = (lo + CHUNK).min(hi);
        p[wi].0 = e;
        Some((lo, e))
    };
    // milestone 16: a declaration that runs longer than this hands the rest
    // of its chunk to the other workers (`spill`), so a few heavy
    // declarations next to each other (reachability's `decide` proofs) do
    // not run one after another on one worker
    const SPILL_MS: u128 = 20;
    let spill: Mutex<Vec<u32>> = Mutex::new(Vec::new());
    // milestone 42: GRUSZKA_STACK_MB (the deep vectors run at 16 MiB)
    let stack: usize = std::env::var("GRUSZKA_STACK_MB")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&m| (4..=1 << 20).contains(&m))
        .map_or(1 << 30, |m| m << 20);
    let stack_limit = stack - (stack / 4).min(64 << 20);
    // per worker: declaration being checked (u32::MAX: none)
    let running: Vec<AtomicU32> = (0..active).map(|_| AtomicU32::new(u32::MAX)).collect();
    // milestone 37: when each worker's current declaration began (ms since
    // `t_run`), for the progress line
    let t_run = Instant::now();
    let began: Vec<std::sync::atomic::AtomicU64> = (0..active).map(|_| std::sync::atomic::AtomicU64::new(0)).collect();
    let done = std::sync::atomic::AtomicUsize::new(0);
    // milestone 43: declarations not checked because an earlier one (in
    // file order) failed, for the progress line: on AWS a decline left 31
    // of 32 workers idle with 73% of CFSG "to do" and no word of why
    let cancelled = std::sync::atomic::AtomicUsize::new(0);
    let all_done = std::sync::atomic::AtomicBool::new(false);
    // milestone 37: SK_MEM_REPORT=1: each worker's held bytes by group at its end
    let mem_report = std::env::var_os("SK_MEM_REPORT").is_some();

    std::thread::scope(|s| {
        let mut remap_thread = None;
        // milestone 37: `--progress`: declarations checked out of those to
        // check, memory, and the longest-running declarations in flight
        let mut progress_thread = None;
        if let Some(every) = progress {
            let (all_done, running, began, done, cancelled) = (&all_done, &running, &began, &done, &cancelled);
            progress_thread = Some(s.spawn(move || {
                let mut next = every;
                while !all_done.load(Ordering::Relaxed) {
                    let left = std::time::Duration::from_secs(next).saturating_sub(t_run.elapsed());
                    if !left.is_zero() {
                        std::thread::park_timeout(left);
                        continue;
                    }
                    next += every;
                    let now = t_run.elapsed().as_millis() as u64;
                    let mut fl: Vec<(u64, u32)> = Vec::new();
                    for (r, b) in running.iter().zip(began) {
                        let d = r.load(Ordering::Relaxed);
                        if d != u32::MAX {
                            fl.push((now.saturating_sub(b.load(Ordering::Relaxed)), d));
                        }
                    }
                    fl.sort_unstable_by(|a, b| b.cmp(a));
                    let longest: Vec<String> = fl
                        .iter()
                        .take(3)
                        .map(|&(ms, d)| {
                            let (first, _) = env.decl_rows[d as usize];
                            format!("{} ({:.1} s)", env.name_str(env.consts.name(first)), ms as f64 / 1000.0)
                        })
                        .collect();
                    let n = done.load(Ordering::Relaxed);
                    let nc = cancelled.load(Ordering::Relaxed);
                    eprintln!(
                        "progress: {:.0} s, {n}/{no} declarations ({:.1}%){}, {} workers busy, {:.2} GB; longest: {}",
                        now as f64 / 1000.0,
                        100.0 * n as f64 / no.max(1) as f64,
                        if nc > 0 { format!(", {nc} not checked after a failure") } else { String::new() },
                        fl.len(),
                        rss_now() as f64 / 1e9,
                        if longest.is_empty() { "-".to_string() } else { longest.join(", ") }
                    );
                }
            }));
        }
        if remap_on {
            // proof blocks are read from the mapping as declarations need
            // them: map it again once a second, so pages read once do not
            // stay resident for the rest of the run
            // (milestone 24: parked, and woken when the workers are done,
            // instead of polling every 50 ms: the run ended up to 50 ms late)
            let all_done = &all_done;
            remap_thread = Some(s.spawn(move || {
                let mut last = Instant::now();
                while !all_done.load(Ordering::Relaxed) {
                    std::thread::park_timeout(std::time::Duration::from_millis(1000).saturating_sub(last.elapsed()));
                    if !all_done.load(Ordering::Relaxed) && last.elapsed().as_millis() >= 1000 {
                        remap(bytes, path, pinned_file);
                        last = Instant::now();
                    }
                }
            }));
        }
        let mut handles = Vec::new();
        shared.active.store(active as u32, Ordering::Relaxed);
        for wi in 0..active {
            let (status, msgs, running, order, spill, take) = (&status, &msgs, &running, &order, &spill, &take);
            let (traces, trap_k, kin) = (&traces, &trap_k, &kin);
            let (began, done, cancelled) = (&began, &done, &cancelled);
            let h = std::thread::Builder::new()
                .stack_size(stack)
                .spawn_scoped(s, move || {
                    let mut w = Worker::new(env, shared, first_fail, stack_limit, trace_on);
                    #[cfg(feature = "cnt")]
                    natcnt::set_worker(wi);
                    if tc::KNOBS && wi == 0 {
                        w.show_consts();
                    }
                    let mut batch: Vec<u32> = Vec::with_capacity(CHUNK);
                    // counted in `shared.active` while it has work (sessions
                    // size their tables by it)
                    let mut busy = true;
                    loop {
                        // spilled declarations first (one at a time), then a new chunk
                        batch.clear();
                        if let Some(d) = spill.lock().unwrap().pop() {
                            batch.push(d);
                        } else {
                            let Some((start, end)) = take(wi) else {
                                if busy {
                                    busy = false;
                                    shared.active.fetch_sub(1, Ordering::Relaxed);
                                }
                                // Single-declaration batches have no tail to spill.
                                if no <= active {
                                    break;
                                }
                                // others may still spill: wait while any worker runs
                                if running.iter().all(|r| r.load(Ordering::Relaxed) == u32::MAX) && spill.lock().unwrap().is_empty() {
                                    break;
                                }
                                std::thread::sleep(std::time::Duration::from_millis(1));
                                continue;
                            };
                            batch.extend_from_slice(&order[start..end]);
                        }
                        if !busy {
                            busy = true;
                            shared.active.fetch_add(1, Ordering::Relaxed);
                        }
                        let mut bi = 0;
                        while bi < batch.len() {
                            let d32 = batch[bi];
                            bi += 1;
                            let d = d32 as usize;
                            if d32 > first_fail.load(Ordering::Relaxed) {
                                status[d].store(ST_CANCEL, Ordering::Relaxed);
                                cancelled.fetch_add(1, Ordering::Relaxed);
                                continue;
                            }
                            began[wi].store(t_run.elapsed().as_millis() as u64, Ordering::Relaxed);
                            running[wi].store(d32, Ordering::Relaxed);
                            let t0 = Instant::now();
                            let st0 = if decl_instr { Some((w.stats.clone(), w.ticks)) } else { None };
                            let i0 = if decl_instr { instr_now() } else { 0 };
                            if trace_on {
                                // the trap of --kompot-trap, or of a carried declaration in the sample
                                let trap: Option<&[u64]> = match (trap_k, kin) {
                                    (Some((t, reads)), _) if *t == d32 => Some(reads),
                                    // one carried by its trace with its listed reads
                                    // and closure; one carried by its static key
                                    // (untraced) with its Merkle closure: both
                                    // derived before the check (`allow_lists`)
                                    (_, Some(ki)) if ki.sample[d] => {
                                        let i = ki.allow.binary_search_by_key(&d32, |x| x.0).expect("a sampled declaration has its allow-list");
                                        Some(&ki.allow[i].1)
                                    }
                                    _ => None,
                                };
                                w.kompot_begin(d32, trap);
                            }
                            let mut r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| w.check_decl(d32)));
                            // milestone 35: a block did not fit the worker's arena: the
                            // declaration runs again in the overflow arenas, whose size
                            // does not depend on the number of workers
                            if w.arena_full && !matches!(r, Ok(Ok(()) | Err(Stop::Cancel))) {
                                if r.is_err() {
                                    w.after_panic();
                                }
                                let mut g = env::region().big.lock().unwrap_or_else(|e| e.into_inner());
                                let big = g.as_mut().expect("overflow arenas taken before the layout");
                                w.swap_big(big);
                                r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| w.check_decl(d32)));
                                if r.is_err() {
                                    w.after_panic();
                                }
                                // a block left out (a theorem not unfolded) may have
                                // led to a rejection: declined
                                if w.arena_full && matches!(r, Ok(Err(Stop::Reject))) {
                                    r = Ok(tc::decline("the block arena is full"));
                                }
                                w.swap_big(big);
                                w.stats.big_runs += 1;
                            }
                            if decl_instr {
                                let i1 = instr_now();
                                let (first, _) = env.decl_rows[d];
                                let (a, tk0) = st0.unwrap();
                                let b = &w.stats;
                                eprintln!(
                                    "DI\t{d}\t{}\t{}\t{}\tticks {}\twhnf {}\tunfold {}\tdeq {}\tdeq_hit {}\tinfer {}\tinfer_calls {}\teval {}\tinterns {}\t{}",
                                    env.name_str(env.consts.name(first)),
                                    i1.wrapping_sub(i0),
                                    t0.elapsed().as_nanos(),
                                    w.ticks.wrapping_sub(tk0),
                                    b.whnf_misses - a.whnf_misses,
                                    b.unfolds - a.unfolds,
                                    b.defeq_calls - a.defeq_calls,
                                    b.defeq_cache_hits - a.defeq_cache_hits,
                                    b.infer_misses - a.infer_misses,
                                    b.infer_calls - a.infer_calls,
                                    b.evals - a.evals,
                                    b.interns - a.interns,
                                    w.table_report()
                                );
                            }
                            if trace_on {
                                *traces[d].lock().unwrap() = Some(w.tr.take());
                            }
                            let (st, msg) = match r {
                                Ok(Ok(())) => (ST_OK, None),
                                Ok(Err(Stop::Reject)) => (ST_REJECT, Some(tc::stop_msg())),
                                Ok(Err(Stop::Decline)) => (ST_DECLINE, Some(tc::stop_msg())),
                                Ok(Err(Stop::Cancel)) => (ST_CANCEL, None),
                                Ok(Err(Stop::Budget)) => (ST_DECLINE, Some("probe budget escaped".into())),
                                Ok(Err(Stop::Deep)) => (ST_DECLINE, Some("deep work escaped".into())),
                                Ok(Err(Stop::Ground)) => (ST_DECLINE, Some("ground machine stop escaped".into())),
                                Err(p) => {
                                    w.after_panic();
                                    let m = p
                                        .downcast_ref::<String>()
                                        .cloned()
                                        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                                        .unwrap_or_default();
                                    (ST_DECLINE, Some(format!("internal error: {m}")))
                                }
                            };
                            if st == ST_REJECT || st == ST_DECLINE {
                                let before = first_fail.fetch_min(d32, Ordering::Relaxed);
                                let msg = msg.unwrap();
                                // milestone 43: with --progress, a failure is told when
                                // it happens (the run still waits for the declarations
                                // before it in the file, to name the first failure)
                                if progress.is_some() && d32 < before {
                                    let (first, _) = env.decl_rows[d];
                                    eprintln!(
                                        "progress: {} {}: {msg} (the declarations after it in the file are not checked)",
                                        if st == ST_REJECT { "rejected" } else { "declined" },
                                        env.name_str(env.consts.name(first))
                                    );
                                }
                                msgs.lock().unwrap().push((d32, msg));
                            }
                            status[d].store(st, Ordering::Relaxed);
                            done.fetch_add(1, Ordering::Relaxed);
                            if t0.elapsed().as_millis() > SPILL_MS && bi < batch.len() {
                                // hand the rest over before this worker says it is idle
                                spill.lock().unwrap().extend(batch[bi..].iter().rev());
                                bi = batch.len();
                            }
                            running[wi].store(u32::MAX, Ordering::Relaxed);
                        }
                    }
                    // milestone 24: the process exits after the verdict; freeing
                    // a worker's tables here only delayed it
                    w.dump_unfold_hist();
                    #[cfg(feature = "cnt")]
                    natcnt::flush();
                    if mem_report {
                        eprintln!("MEM worker {wi}: {} deep_up {} ckpts {} late {}/{}", w.mem_report(), w.stats.deep_up, w.stats.ckpts, w.stats.late, w.stats.late_ld);
                    }
                    if tc::KNOBS && (w.stats.pfirst[0] > 0 || w.stats.ktrap[0] > 0) {
                        eprintln!("PFIRST worker {wi}: taken {} equal {} ktrap {} ticks {}", w.stats.pfirst[0], w.stats.pfirst[1], w.stats.ktrap[0], w.stats.ktrap[1]);
                    }
                    // attempts by kind: opened / answered / own stop / won / ticks
                    if tc::STATS && w.stats.att.iter().any(|a| a[0] > 0) {
                        let kinds: Vec<String> = (0..tc::ATT_KINDS).filter(|&k| w.stats.att[k][0] > 0).map(|k| {
                            let a = w.stats.att[k];
                            format!("{} {}/{}/{}/{}/{}", tc::ATT_NAMES[k], a[0], a[1], a[2], a[3], a[4])
                        }).collect();
                        eprintln!("ATTEMPTS worker {wi}: {} dead {} deep {}", kinds.join(", "), w.stats.att_dead, w.stats.att_deep);
                    }
                    if tc::STATS && w.stats.race[0] > 0 {
                        let r = w.stats.race;
                        eprintln!("RACE worker {wi}: opened {} rounds {} won K {} M {} N {} R {} R-past {} out K {} M {} N undecided {} ticks repeated {} values given back {}", r[0], r[1], r[2], r[3], r[10], r[4], r[5], r[6], r[7], r[11], r[8], r[9]);
                    }
                    if tc::STATS && w.stats.debt[4] + w.stats.debt[5] > 0 {
                        let d = w.stats.debt;
                        eprintln!("DEBT worker {wi}: owed {} cut {} most lost {} sat out {} won after owing {} retried {}", d[4], d[3], d[2], d[0], d[1], d[5]);
                    }
                    if tc::STATS && w.stats.rrace.iter().any(|&x| x > 0) {
                        let r = w.stats.rrace;
                        eprintln!("RRACE worker {wi}: first A {} won U {} U false {} then A true {} A true {} A false {} reference A {}", r[0], r[1], r[2], r[3], r[4], r[5], r[6]);
                    }
                    if tc::STATS && w.stats.rules[0] + w.stats.rules[1] > 0 {
                        let r = w.stats.rules;
                        eprintln!("RULES worker {wi}: derived {} none {} fires {} misses {}", r[0], r[1], r[2], r[3]);
                    }
                    if w.stats.big_runs > 0 {
                        eprintln!("note: worker {wi}: {} declarations ran in the overflow arenas", w.stats.big_runs);
                    }
                    std::mem::forget(w);
                })
                .expect("spawn");
            handles.push(h);
        }
        for h in handles {
            let _ = h.join();
        }
        all_done.store(true, Ordering::Relaxed);
        if let Some(h) = &remap_thread {
            h.thread().unpark();
        }
        if let Some(h) = &progress_thread {
            h.thread().unpark();
        }
    });
    #[cfg(feature = "cnt")]
    if decl_instr {
        for (i, c) in tc::THUNK_KINDS.iter().enumerate().take(1024) {
            let c = c.load(Ordering::Relaxed);
            if c > 0 {
                eprintln!("TK term kind {} head kind {} head val {} count {c}", i / 64, (i % 64) / 5, (i % 64) % 5);
            }
        }
        let made = tc::THUNK_KINDS[tc::P_MADE].load(Ordering::Relaxed).max(1);
        let mut tot = 0u64;
        for (k, name) in tc::P_NAMES_LIST.iter().enumerate() {
            let c = tc::THUNK_KINDS[tc::P_BASE + k].load(Ordering::Relaxed);
            if c > 0 {
                if tc::P_BASE + k != tc::P_MADE && tc::P_BASE + k != tc::P_INTERN_CALLS {
                    tot += c;
                }
                eprintln!("PR {:<20} {:>12} {:>7.3} per value", name, c, c as f64 / made as f64);
            }
        }
        eprintln!("PR {:<20} {:>12} {:>7.3} per value (values made {})", "TOTAL probes", tot, tot as f64 / made as f64, made);
        tc::spines::loc::report();
    }
    #[cfg(feature = "cnt")]
    natcnt::report();
    if tc::KNOBS && std::env::var_os("SK_SH_STATS").is_some() {
        let g = |i: usize| tc::SHK[i].load(Ordering::Relaxed);
        eprintln!("SHK calls {} nodes {} noshape {} tagmatch {} hits {} miss-ticks {} verify-nodes {} verify-fail {} offs {} wouldhit-timer {}", g(0), g(1), g(2), g(3), g(4), g(5), g(6), g(7), g(8), g(9));
        eprintln!("CANONARG outer-arg-thunks {} timer {} (24 MHz) thm-headed {} timer {}", g(161), g(160), g(163), g(162));
        eprintln!("PROJRED const-defn->ctor {} timer {} | other->ctor {} timer {} | stuck {} timer {} | const-defn repeat (value,idx) in session {} timer {}", g(170), g(171), g(172), g(173), g(174), g(175), g(176), g(177));
        eprintln!("LAMFV recorded-with-fv {} lam_type_at-hits {} rejected-mentions-y {}", g(150), g(151), g(152));
        eprintln!("SHBR calls all {} used {} other {} | hits all {} used {} other {}", g(110), g(111), g(112), g(100), g(101), g(102));
        for c in 0..20 { if g(20 + c) > 0 { eprintln!("SHC kind {} used {} misses {} timer {} would {} wtimer {}", c / 4, c % 4, g(20 + c), g(40 + c), g(60 + c), g(80 + c)); } }
    }
    #[cfg(feature = "cnt")]
    {
        let g = |i: usize| tc::THUNK_KINDS[i].load(Ordering::Relaxed);
        eprintln!("H1 open-check-misses {} ticks(outer) {} rep-decl {} ticks {} rep-sess {} ticks {} unnamed {} | closed-misses {} ticks(outer) {} | all-decl-ticks {} | H3 ifr-lp-other {} ifr-lp-inferonly {} | sessions {} | rep-decl same-term {} other-term {}",
            g(1160), g(1161), g(1162), g(1163), g(1164), g(1165), g(1166), g(1169), g(1170), g(1167), g(1168), g(1171), g(1172), g(1173), g(1174));
        eprintln!("SH open check {} infer {} nokey {} | check rep-decl {} ticks {} rep-sess {} ticks {} | infer rep-decl {} ticks {} rep-sess {} ticks {} | memo-hits {} nodes {} eq-nodes {} | rep same-t {} main {} verify-fail {}",
            g(1176), g(1177), g(1178), g(1180), g(1181), g(1182), g(1183), g(1184), g(1185), g(1186), g(1187), g(1188), g(1189), g(1193), g(1190), g(1191), g(1192));
        eprintln!("SH main-nodes {}", g(1060));
        for b in 0..11 { if g(1062 + b) > 0 { eprintln!("SHB nodes<2^{b} misses {} nodes {} rep-ticks {}", g(1062 + b), g(1073 + b), g(1084 + b)); } }
    }
    // before the verdict: `finish` exits at the first failure. A full check
    // writes its outcomes, rejections included. A check with carried
    // outcomes writes only when every declaration it checked was accepted:
    // a failure anywhere (in the sample above all) means the carried
    // outcomes are not to be trusted, and no file may hand them on. A file
    // left at that path by an earlier run goes too, and so does one a
    // failed write left half-written.
    let all_ok = (0..nd).all(|d| status[d].load(Ordering::Relaxed) == ST_OK);
    // Kompot rule 1: the executable and the Susz file are still the ones
    // pinned when the run started, or nothing is written or reported
    if let Some(p) = &pins {
        if let Err(m) = p.verify() {
            if let Some(out) = &kompot_out {
                let _ = std::fs::remove_file(out);
            }
            eprintln!("kompot: {m}: no Kompot file written, no result reported");
            finish(2, &format!("declined: kompot: {m}; run a full check"));
        }
    }
    if let Some(out) = &kompot_out {
        if kin.is_some() && !all_ok {
            let _ = std::fs::remove_file(out);
            eprintln!("kompot: {out} not written: a declaration failed in a check with carried outcomes; run a full check");
        } else if let Err(m) = write_kompot(out, bytes, pins.as_ref().expect("tracing"), env, workers, &status, &traces, kin.as_ref()) {
            let _ = std::fs::remove_file(out);
            eprintln!("kompot: {m}");
            if m.contains("uncarryable") {
                finish(2, &format!("declined: kompot: {m}"));
            }
        }
    }
    let msgs = msgs.into_inner().unwrap();
    for d in 0..nd {
        match status[d].load(Ordering::Relaxed) {
            ST_OK => continue,
            ST_REJECT | ST_DECLINE => {
                let m = msgs.iter().find(|x| x.0 == d as u32).map(|x| x.1.clone()).unwrap_or_default();
                let (first, _) = env.decl_rows[d];
                let name = env.name_str(env.consts.name(first));
                if kin.as_ref().is_some_and(|ki| ki.sample[d]) {
                    eprintln!("kompot: {name} was carried and failed in the sample: the carried outcomes are not to be trusted; run a full check");
                    finish(2, &format!("declined: {name} was carried and failed in the sample ({m}); run a full check"));
                }
                if status[d].load(Ordering::Relaxed) == ST_REJECT {
                    finish(1, &format!("rejected: {name}: {m}"));
                } else {
                    finish(2, &format!("declined: {name}: {m}"));
                }
            }
            _ => finish(2, &format!("declined: declaration {d} was not checked (internal)")),
        }
    }
    // milestone 26: a subset check never says accepted
    if let (Some(names), Some((_, targets))) = (&only_names, &part) {
        let n = targets.len();
        let many = if n == 1 { String::new() } else { format!("{n} declarations; ") };
        finish(0, &format!("checked: {} ({many}subset; {unchecked} earlier declarations admitted unchecked)", names.join(",")));
    }
    if let Some(ki) = &kin {
        let m = (0..nd).filter(|&d| ki.carried[d] && !ki.sample[d]).count();
        finish(0, &format!("accepted ({} checked, {m} carried from {})", nd - m, susz::digest::hex(&ki.k.binding.carried_from)));
    }
    finish(0, "accepted");
}

/// Workers by default: one per physical core among the CPUs this process
/// may run on. An SMT sibling shares its core's units, L1, L2 and TLB, and
/// Gruszka keeps a core busy: on a 64-core x86 (128 threads) the Riemann
/// hypothesis claim took 124 s at 64 workers and 133 s at 128, with 48% more
/// cycles. Linux reads each allowed CPU's `thread_siblings_list`; elsewhere
/// (and on any doubt) `available_parallelism`.
// Pear trees want little nitro: too much of it grows leaves, not fruit.
fn default_workers() -> usize {
    let all = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    #[cfg(target_os = "linux")]
    {
        unsafe extern "C" {
            fn sched_getaffinity(pid: i32, size: usize, mask: *mut u64) -> i32;
        }
        let mut mask = [0u64; 16];
        if unsafe { sched_getaffinity(0, std::mem::size_of_val(&mask), mask.as_mut_ptr()) } == 0 {
            let mut cores = std::collections::HashSet::new();
            for cpu in 0..1024usize {
                if mask[cpu / 64] >> (cpu % 64) & 1 == 0 {
                    continue;
                }
                match std::fs::read_to_string(format!("/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")) {
                    Ok(l) => {
                        cores.insert(l.trim().to_string());
                    }
                    Err(_) => return all,
                }
            }
            if !cores.is_empty() {
                return cores.len().min(all).max(1);
            }
        }
    }
    all
}
