#![forbid(unsafe_code)]
use std::{env, fs, process::ExitCode};
// verus-boundary 57fbe1774863eed27b9f9dc869dccd783139c9969eeb7691bd99c362a2ba6915 Reads Rust output and reports the position returned by the verified comparison.
fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let (Some(path), None) = (args.next(), args.next()) else {
        return ExitCode::from(2);
    };
    let Ok(actual) = fs::read(path) else {
        return ExitCode::from(2);
    };
    let expected = include_bytes!("../../../tests/ch38.goal");
    if let Some(i) = omega64mmx_core::mismatch(expected, &actual) {
        let line = 1 + expected[..i].iter().filter(|b| **b == b'\n').count();
        eprintln!("unexpected observation at line {line}, byte {i}");
        return ExitCode::FAILURE;
    }
    println!("Rust output matches every expected observation");
    ExitCode::SUCCESS
}
