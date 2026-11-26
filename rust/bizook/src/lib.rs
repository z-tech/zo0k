//! bizook3: zero-knowledge opening of one linear form, with product and
//! GF(2^16)-membership relations, for vectors over GF(2^128).
//!
//! Experimental. The construction is new and has no published security
//! proof; DESIGN.md states the protocol and the error terms it is tuned to.
pub mod code;
pub mod ffi;
pub mod field;
pub mod merkle;
pub mod protocol;
pub mod sha;
mod work;

pub use field::F128;
pub use protocol::{commit, security_bits, verify, Committed, Layout, Triple};

#[cfg(test)]
mod tests;
