//! Keep each original question bound to its rows, statements and Rust calls.
#![forbid(unsafe_code)]
#[path = "../src/joint.rs"]
mod joint;
#[path = "../../../tests/native.rs"]
mod native;

use omega64mmx_core::arithmetic_question::{
    columns, match_target, Operation, PairError, Question, TargetError,
};
use omega64mmx_core::arithmetic_source::{check_graph, parse, Error, GraphError, Problem, LIMIT};
use std::collections::BTreeSet;
use std::fmt::Write as _;

fn question(name: &str, op: Operation, result: u64) -> Question<'_> {
    Question { name: name.as_bytes(), op, left: 0, right: 0, result }
}

fn check_o64(genesis: &[u8], source: &str, target: &[u8]) -> Option<usize> {
    check_graph(genesis, source.as_bytes(), target).ok()
}

fn source_error(source: &str) -> (usize, Problem) {
    match check_graph(b"fixed\n", source.as_bytes(), b"") {
        Err(GraphError::Source(Error { line, problem })) => (line, problem),
        other => panic!("wrong layer for {source:?}: {other:?}"),
    }
}

#[test]
fn native_k3_preserves_six_rejection_families() {
    let mut totals = [0; 6];
    let mut third_rows = BTreeSet::new();
    for seed in 0..64 {
        let (third, counts) = native::run_seed(seed, |_, _, _| {});
        assert!(third_rows.insert(third));
        for (total, count) in totals.iter_mut().zip(counts) {
            *total += count;
        }
    }
    assert_eq!(third_rows.len(), 64);
    assert_eq!(totals, [4096, 4096, 4096, 4096, 64, 64]);
}

#[test]
fn all_columns_are_bound_to_the_original_request() {
    let genesis = b"fixed genesis\n";
    let request = [question("zero", Operation::Add, 0)];
    // A 64-column all-zero addition has initial flag zero and never carries.
    let board = " ok".repeat(64);
    let witness = " ( sum000 ok bad )".repeat(64);
    let sound = " ( add000 ok bad bad bad )".repeat(64);
    let target = format!(
        "fixed genesis\ntheorem zero_witness: $ board{board} $ > $ board{witness} $;\n\
         theorem zero_sound: $ board{board} $ > $ board{sound} $;\n"
    );
    assert_eq!(match_target(genesis, &request, target.as_bytes()), Ok(1));
    for changed in [
        target.replacen("add000 ok bad bad bad", "add000 ok ok bad bad", 1),
        target.replacen("add000 ok bad bad bad", "add001 bad bad ok bad", 1),
        target.replacen("add000 ok bad bad bad", "add000 bad ok bad bad", 1),
        target.replacen("sum000 ok bad", "sum000 bad ok", 1),
        target.replacen("add000 ok bad bad bad", "sub000 ok bad bad bad", 1),
        format!("{target}\n"),
    ] {
        assert!(match_target(genesis, &request, changed.as_bytes()).is_err(), "{changed}");
    }
}

#[test]
fn rejects_reordering_and_alternate_receiver_data() {
    let genesis = b"fixed genesis\n";
    let board = " ok".repeat(64);
    let witness = " ( sum000 ok bad )".repeat(64);
    let addition = " ( add000 ok bad bad bad )".repeat(64);
    let subtraction = " ( sub000 ok bad bad bad )".repeat(64);
    let a = format!("theorem a_witness: $ board{board} $ > $ board{witness} $;\n\
                     theorem a_sound: $ board{board} $ > $ board{addition} $;\n");
    let b = format!("theorem b_witness: $ board{board} $ > $ board{witness} $;\n\
                     theorem b_sound: $ board{board} $ > $ board{subtraction} $;\n");
    let add = question("a", Operation::Add, 0);
    let sub = question("b", Operation::Sub, 0);
    let target = format!("fixed genesis\n{a}{b}");
    let check = |genesis: &[u8], selected: &[Question<'_>], target: &[u8]| {
        match_target(genesis, selected, target)
    };
    assert_eq!(check(genesis, &[add, sub], target.as_bytes()), Ok(2));
    assert!(check(genesis, &[add, sub], format!("fixed genesis\n{b}{a}").as_bytes()).is_err());
    assert!(check(genesis, &[add, sub], &target.as_bytes()[..target.len() - 1]).is_err());
    assert!(check(b"different genesis\n", &[add, sub], target.as_bytes()).is_err());
    assert!(check(genesis, &[question("a", Operation::Add, 1), sub], target.as_bytes()).is_err());
    assert!(check(genesis, &[add, question("a", Operation::Sub, 0)], target.as_bytes()).is_err());
}

#[test]
fn receiver_smoke_requests_have_consistent_words() {
    for (op, left, right, result) in [
        (Operation::Add, 56, 8, 64),
        (Operation::Add, u64::MAX, 1, 0),
        (Operation::Sub, 64, 8, 56),
        (Operation::Sub, 0, 1, u64::MAX),
    ] {
        assert!(columns(op, left, right, result).is_some());
        assert!(columns(op, left, right, result ^ 1).is_none());
    }
}

#[test]
fn graph_checks_raw_wiring_even_when_both_prior_words_are_zero() {
    let genesis = b"fixed genesis\n";
    let source = "plus 0 0 0\nplus 0 0 0\nplus $0 $1 0";
    let board = " ok".repeat(64);
    let witness = " ( sum000 ok bad )".repeat(64);
    let sound = " ( add000 ok bad bad bad )".repeat(64);
    let mut target = String::from("fixed genesis\n");
    for name in ["row0op22ref0x0y0z0", "row1op22ref0x0y0z0", "row2op22ref3x0y1z0"] {
        writeln!(target, "theorem {name}_witness: $ board{board} $ > $ board{witness} $;").unwrap();
        writeln!(target, "theorem {name}_sound: $ board{board} $ > $ board{sound} $;").unwrap();
    }
    assert_eq!(check_o64(genesis, source, target.as_bytes()), Some(3));
    let swapped = check_graph(genesis, b"plus 0 0 0\nplus 0 0 0\nplus $1 $0 0", target.as_bytes());
    let Err(GraphError::Target(TargetError::Pair { row, error, .. }, rows)) = swapped else {
        panic!("wrong layer");
    };
    assert_eq!((row, rows[2].name.as_slice()), (2, b"row2op22ref3x1y0z0".as_slice()));
    assert!(matches!(error, PairError::Difference { witness: true, .. }), "{error:?}");
}

#[test]
fn graph_keeps_physical_lines_and_semantic_slots_distinct() {
    let input = "# heading\r\n\nplus\t0xFFFFffffFFFFffff\x0c01 0 # wraps\r\n\
                 minus $00 1 0\nneg $1 0 0";
    let rows = parse(input.as_bytes()).unwrap();
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[0].name, b"row0op22ref0x18446744073709551615y1z0");
    assert_eq!(rows[0].result, 0);
    assert_eq!(rows[1].name, b"row1op24ref1x0y1z0");
    assert_eq!(rows[1].result, u64::MAX);
    assert_eq!(rows[2].name, b"row2op32ref1x1y0z0");
    assert_eq!(rows[2].op, Operation::Sub);
    assert_eq!((rows[2].left, rows[2].right, rows[2].result), (0, u64::MAX, 1));
}

#[test]
fn graph_rejects_out_of_range_references_and_nonzero_padding() {
    use Problem::*;
    for (source, line, problem) in [
        ("# comment\n\nplus $0 0 0", 3, Reference(1)),
        ("plus 0 0 0\nminus 1 $2 0", 2, Reference(2)),
        ("plus 0 0 0\nneg 0 $0 0", 2, NegPadding),
        ("plus 0 0 0\nplus 0 0 $0", 2, Padding),
        ("plus 0 0 1", 1, Padding),
        ("plus +1 0 0", 1, Operand(1)),
        ("plus 0x10000000000000000 0 0", 1, Operand(1)),
        ("plus 0 0 0\nneg 1 1 0 extra\n", 2, NegPadding),
        ("neg 1 1 bad", 1, NegPadding),
        ("crt 1 3 5", 1, CrtDomain),
        ("crt 1 3 $0", 1, Reference(3)),
        ("plus 0 0 1 extra", 1, Padding),
        ("plus 0 0 0 0", 1, Extra),
        // No physical line is at fault when the source has no rows.
        ("# empty", 0, Empty),
    ] {
        assert_eq!(source_error(source), (line, problem), "{source:?}");
    }
    let source = "plus 0 0 0\n".repeat(LIMIT);
    assert_eq!(parse(source.as_bytes()).unwrap().len(), LIMIT);
    assert_eq!(source_error(&(source + "plus 0 0 0")), (4097, Limit));
}

#[test]
fn correct_question_still_needs_its_proof_and_fixed_genesis() {
    use omega64mm0_core::GENESIS;
    let board = " ok".repeat(64);
    let witness = " ( sum000 ok bad )".repeat(64);
    let sound = " ( add000 ok bad bad bad )".repeat(64);
    let pair = format!(
        "theorem row0op22ref0x0y0z0_witness: $ board{board} $ > $ board{witness} $;\n\
         theorem row0op22ref0x0y0z0_sound: $ board{board} $ > $ board{sound} $;\n"
    );
    let target = [GENESIS.as_slice(), pair.as_bytes()].concat();
    let source = "plus 0 0 0";
    assert_eq!(check_o64(GENESIS, source, &target), Some(1));
    assert!(matches!(joint::verify(GENESIS, source.as_bytes(), &target, b"", None), Err(joint::Failure::Proof(_))));
    assert!(matches!(joint::verify(GENESIS, b"minus 0 0 0", &target, b"", None), Err(joint::Failure::Question(GraphError::Target(..)))));
    let other = b"fixed genesis\n";
    let forged = [other.as_slice(), pair.as_bytes()].concat();
    assert!(matches!(joint::verify(other, source.as_bytes(), &forged, b"", None), Err(joint::Failure::Proof("GENESIS_MISMATCH"))));
}

#[test]
fn rust_binding_preserves_edges_and_checks_the_entire_file() {
    use omega64lang_core::business_render::ProgramError;
    use omega64mm0_core::GENESIS;
    let source = b"plus 0 0 0\nplus 0 0 0\nplus $0 $1 0";
    let board = " ok".repeat(64);
    let witness = " ( sum000 ok bad )".repeat(64);
    let sound = " ( add000 ok bad bad bad )".repeat(64);
    let mut target = String::from_utf8(GENESIS.to_vec()).unwrap();
    for name in ["row0op22ref0x0y0z0", "row1op22ref0x0y0z0", "row2op22ref3x0y1z0"] {
        writeln!(target, "theorem {name}_witness: $ board{board} $ > $ board{witness} $;").unwrap();
        writeln!(target, "theorem {name}_sound: $ board{board} $ > $ board{sound} $;").unwrap();
    }
    let prefix = omega64lang_core::business_runtime::proved_prefix().unwrap();
    let reference = prefix + "fn main(){\n";
    let rust = reference.clone() + "let v0=m_row(\"plus\",0,22,0u64,0u64,0u64);\n\
        let v1=m_row(\"plus\",1,22,0u64,0u64,0u64);\n\
        let v2=m_row(\"plus\",2,22,v0,v1,0u64);\n}\n";
    let check = |p: &str, r: &str| joint::verify(
        GENESIS, source, target.as_bytes(), b"", Some((p.as_bytes(), r.as_bytes())),
    );
    // Correct Rust must reach the independent proof check, which rejects an empty MMB.
    assert!(matches!(check(&rust, &reference), Err(joint::Failure::Proof(_))));
    for altered in [
        rust.replace("22,v0,v1,", "22,v1,v0,"),
        rust.replace("22,v0,v1,", "22,0u64,v1,"),
        rust.replace("22,v0,v1,", "24,v0,v1,"),
        rust.replace("v0,v1,0u64", "v0,v1,v0"),
        rust.replace("\"plus\",2", "\"minus\",2"),
        rust.trim_end().to_owned(),
        rust.clone() + "\0",
    ] {
        assert!(matches!(check(&altered, &reference), Err(joint::Failure::Rust(ProgramError::Body(..)))));
    }
    let altered = format!("!{}", &rust[1..]);
    assert!(matches!(check(&altered, &reference), Err(joint::Failure::Rust(ProgramError::Prefix(0)))));
    assert!(matches!(check(&rust, &rust), Err(joint::Failure::Rust(ProgramError::InvalidEntry))));
}

#[test]
fn crt_rust_binding_checks_the_name_and_the_third_reference() {
    use omega64lang_core::business_render::ProgramError;
    use omega64mm0_core::GENESIS;
    let source = b"plus 0 0 0\ncrt 0 0 $0";
    let mut target = String::from_utf8(GENESIS.to_vec()).unwrap();
    let board = " ok".repeat(64);
    let witness = " ( sum000 ok bad )".repeat(64);
    for (name, op) in [("row0op22ref0x0y0z0", "add"), ("row1op13ref4x0y0z0", "sub")] {
        let sound = format!(" ( {op}000 ok bad bad bad )").repeat(64);
        writeln!(target, "theorem {name}_witness: $ board{board} $ > $ board{witness} $;").unwrap();
        writeln!(target, "theorem {name}_sound: $ board{board} $ > $ board{sound} $;").unwrap();
    }
    let reference = omega64lang_core::business_runtime::proved_prefix().unwrap() + "fn main(){\n";
    let rust = reference.clone() + "let v0=m_row(\"plus\",0,22,0u64,0u64,0u64);\n\
        let v1=m_row(\"crt\",1,13,0u64,0u64,v0);\n}\n";
    let check = |p: &str| joint::verify(
        GENESIS, source, target.as_bytes(), b"", Some((p.as_bytes(), reference.as_bytes())),
    );
    assert!(matches!(check(&rust), Err(joint::Failure::Proof(_))));
    for altered in [rust.replace("\"crt\"", "\"rem\""), rust.replace(",v0)", ",0u64)")] {
        assert!(matches!(check(&altered), Err(joint::Failure::Rust(ProgramError::Body(..)))));
    }
}

#[test]
fn signed_zero_is_scalar_but_not_a_crt_residue() {
    use omega64lang_core::business_graph::{ViewError, ViewProblem};
    use omega64mm0_core::GENESIS;
    let board = " ok".repeat(64);
    let witness = " ( sum000 ok bad )".repeat(64);
    for (source, tag, kind) in [
        ("dot 0 0 0\ntimes $0 0 0", "row1op23ref1x0y0z0", "add"),
        ("dot 0 0 0\ncrt 0 0 $0", "row1op13ref4x0y0z0", "sub"),
    ] {
        let mut target = String::from_utf8(GENESIS.to_vec()).unwrap();
        for (name, op) in [("row0op9ref0x0y0z0", "add"), (tag, kind)] {
            let sound = format!(" ( {op}000 ok bad bad bad )").repeat(64);
            writeln!(target, "theorem {name}_witness: $ board{board} $ > $ board{witness} $;").unwrap();
            writeln!(target, "theorem {name}_sound: $ board{board} $ > $ board{sound} $;").unwrap();
        }
        assert_eq!(check_o64(GENESIS, source, target.as_bytes()), Some(2));
        let result = joint::verify(GENESIS, source.as_bytes(), target.as_bytes(), b"", None);
        if kind == "add" {
            assert!(matches!(result, Err(joint::Failure::Proof(_))));
        } else {
            assert!(matches!(result, Err(joint::Failure::Layout(ViewError {
                row: 1, problem: ViewProblem::Layout(3),
            }))));
        }
    }
}

#[test]
fn meet_rejects_word_references_even_when_all_values_are_zero() {
    use omega64lang_core::business_graph::{ViewError, ViewProblem};
    use omega64mm0_core::GENESIS;
    let source = "plus 0 0 0\nmeet $0 0 0";
    let premise = " ok".repeat(64);
    let mut target = String::from_utf8(GENESIS.to_vec()).unwrap();
    for (name, witness, sound) in [
        ("row0op22ref0x0y0z0", "sum000 ok bad", "add000 ok bad bad bad"),
        ("row1op21ref1x0y0z0", "meet00 ok bad", "meet00 ok bad"),
    ] {
        for (suffix, body) in [("witness", witness), ("sound", sound)] {
            let cells = format!(" ( {body} )").repeat(64);
            writeln!(target, "theorem {name}_{suffix}: $ board{premise} $ > $ board{cells} $;").unwrap();
        }
    }
    assert_eq!(check_o64(GENESIS, source, target.as_bytes()), Some(2));
    for mode in [None, Some((&b""[..], &b""[..]))] {
        assert!(matches!(
            joint::verify(GENESIS, source.as_bytes(), target.as_bytes(), b"", mode),
            Err(joint::Failure::Layout(ViewError { row: 1, problem: ViewProblem::Layout(1) }))
        ));
    }
}

#[test]
fn matrix_inputs_reject_word_references_even_for_zero() {
    use omega64lang_core::business_graph::{ViewError, ViewProblem};
    use omega64mm0_core::GENESIS;
    let premise = " ok".repeat(64);
    for (op, id, mask) in [
        ("pinch", 1, 0x8040201008040201u64),
        ("coherence", 2, 0x7fbfdfeff7fbfdfe),
        ("transpose", 3, u64::MAX),
    ] {
        let source = format!("plus 0 0 0\n{op} $0 0 0");
        let mut target = String::from_utf8(GENESIS.to_vec()).unwrap();
        for (suffix, body) in [("witness", "sum000 ok bad"), ("sound", "add000 ok bad bad bad")] {
            let cells = format!(" ( {body} )").repeat(64);
            writeln!(target, "theorem row0op22ref0x0y0z0_{suffix}: $ board{premise} $ > $ board{cells} $;").unwrap();
        }
        let mut cells = String::new();
        for bit in 0..64 {
            write!(cells, " ( meet0{} ok bad )", mask >> bit & 1).unwrap();
        }
        for suffix in ["witness", "sound"] {
            writeln!(target, "theorem row1op{id}ref1x0y0z0_{suffix}: $ board{premise} $ > $ board{cells} $;").unwrap();
        }
        assert_eq!(check_o64(GENESIS, &source, target.as_bytes()), Some(2));
        for mode in [None, Some((&b""[..], &b""[..]))] {
            assert!(matches!(
                joint::verify(GENESIS, source.as_bytes(), target.as_bytes(), b"", mode),
                Err(joint::Failure::Layout(ViewError { row: 1, problem: ViewProblem::Layout(1) }))
            ), "{op}");
        }
    }
}

#[test]
fn transpose_rejects_a_plane_even_when_bit_zero_is_unchanged() {
    use omega64lang_core::business_graph::{ViewError, ViewProblem};
    use omega64mm0_core::GENESIS;
    let source = "plane 63 0 0\ntranspose $0 0 0";
    let premise = " ok".repeat(64);
    let mut target = String::from_utf8(GENESIS.to_vec()).unwrap();
    for (row, name) in ["row0op15ref0x63y0z0", "row1op3ref1x0y0z0"].iter().enumerate() {
        let mut cells = String::new();
        for i in 0..64 {
            let (a, b) = if row == 0 { (i % 8 == 0, i / 8 == 0) } else { (i == 0, true) };
            let slots = if a && b { "bad ok" } else { "ok bad" };
            write!(cells, " ( meet{}{} {slots} )", a as u8, b as u8).unwrap();
        }
        for suffix in ["witness", "sound"] {
            writeln!(target, "theorem {name}_{suffix}: $ board{premise} $ > $ board{cells} $;").unwrap();
        }
    }
    assert_eq!(check_o64(GENESIS, source, target.as_bytes()), Some(2));
    for mode in [None, Some((&b""[..], &b""[..]))] {
        assert!(matches!(
            joint::verify(GENESIS, source.as_bytes(), target.as_bytes(), b"", mode),
            Err(joint::Failure::Layout(ViewError { row: 1, problem: ViewProblem::Layout(1) }))
        ));
    }
}
