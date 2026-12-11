//! The checker without Kompot's tracer: a plain run (Arena, every check
//! without --brew, --drink or --kompot-trap).

/// This copy records nothing (`env::KOMPOT`, `kernel::TRACING`).
const TRACE: bool = false;

/// Tokens only the tracing copy has: dropped here.
macro_rules! traced {
    ($($t:tt)*) => {};
}

/// Tokens only this copy has.
macro_rules! untraced {
    ($($t:tt)*) => { $($t)* };
}

#[path = "kernel/mod.rs"]
pub mod kernel;
pub use kernel::run;
