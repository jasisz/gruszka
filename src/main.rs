//! gruszka: a Lean 4 kernel built around Susz (src/lib.rs has the usage).
//!
//! The checker is compiled twice (src/lib.rs): `gruszka::plain` (nothing
//! traced) and `gruszka::trace` (Kompot's TRACES, every declaration on its
//! own). This binary picks one, once, from the arguments.

#[cfg(feature = "mimalloc")]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let tracing = std::env::args().skip(1).any(|a| a == "--brew" || a == "--drink" || a == "--kompot-trap");
    if tracing {
        gruszka::trace::run();
    } else {
        gruszka::plain::run();
    }
}
