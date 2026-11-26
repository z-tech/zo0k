//! Experimental masked binary-circuit proving components.
//! See DESIGN.md for the protocol and remaining security obligations.
pub mod circuit;
pub mod flock;
pub mod keccak;
pub mod protocol;
mod reduction;
mod sumcheck;

pub use circuit::{Circuit, Gate};
pub use protocol::{PreparedCircuit, prove, verify};

#[cfg(test)]
mod theory_tests;
