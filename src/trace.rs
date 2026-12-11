//! The checker with Kompot's tracer: --brew, --drink and --kompot-trap.

/// This copy records every declaration's reads (`env::KOMPOT`,
/// `kernel::TRACING`).
const TRACE: bool = true;

/// Tokens only this copy has.
macro_rules! traced {
    ($($t:tt)*) => { $($t)* };
}

/// Tokens only the plain copy has: dropped here.
macro_rules! untraced {
    ($($t:tt)*) => {};
}

#[path = "kernel/mod.rs"]
pub mod kernel;
pub use kernel::run;
