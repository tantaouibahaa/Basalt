//! Language server: diagnostics, hover, go-to-definition, document
//! symbols and a goal view (`$/prover/goals`) over JSON-RPC on stdio.
//!
//! * [`json`]: JSON values, parser and serializer;
//! * [`text`]: UTF-16 positions, line maps, `file://` URIs;
//! * [`rpc`]: `Content-Length` framing and JSON-RPC messages;
//! * [`analysis`]: elaborating a document (on top of the cached Prelude)
//!   into diagnostics, hover entries, goal states and symbols;
//! * [`server`]: the main loop and the elaboration worker.

#![forbid(unsafe_code)]

pub mod analysis;
pub mod json;
pub mod rpc;
pub mod server;
pub mod text;
