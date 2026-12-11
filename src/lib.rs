//! gruszka: a Lean 4 kernel built around Susz (src/kernel/mod.rs has the
//! usage).
//!
//! The checker (src/kernel) is compiled twice, as two modules of this one
//! package: `plain` (nothing traced) and `trace` (Kompot's TRACES, every
//! declaration on its own). Each copy is fixed when it is compiled: no
//! test of tracing on the plain copy's paths. The binary (src/main.rs)
//! picks one, once, from the arguments.

pub mod plain;
pub mod trace;
