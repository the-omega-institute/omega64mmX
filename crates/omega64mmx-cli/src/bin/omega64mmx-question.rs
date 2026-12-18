#![forbid(unsafe_code)]

#[path = "../joint.rs"]
mod joint;

use omega64mmx_core::arithmetic_question::{
    is_name, match_target, Operation, PairError, Question, TargetError,
};
#[cfg(test)]
use omega64mmx_core::arithmetic_question::columns;
use omega64mmx_core::arithmetic_source::{check_graph, Error, GraphError, Problem, LIMIT as MAX_QUESTIONS};
use std::collections::BTreeSet;
use std::ffi::OsStr;
#[cfg(test)]
use std::fmt::Write as _;
use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::process::ExitCode;

const SOURCE_LIMIT: usize = 512 * 1024;
const TARGET_LIMIT: usize = 16 * 1024 * 1024;
const PROGRAM_LIMIT: usize = 16 * 1024 * 1024;
const PROOF_LIMIT: usize = 32 * 1024 * 1024;

struct Request<'a> {
    name: &'a str,
    op: Operation,
    left: u64,
    right: u64,
    result: u64,
}

// verus-boundary 3fd7bc3dc9ea86fad41f08fe6471c5dc6a7f5294e0c1dfe37b2b0b4c5d5604de 将接收端控制的行转换为有序算术请求，拒绝非法名称、重复名称与超额输入。
fn requests(text: &str) -> Result<Vec<Request<'_>>, String> {
    let mut seen = BTreeSet::new();
    let mut selected = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        let invalid = || format!("invalid receiver request on line {}", index + 1);
        let &[name, operation, left, right, result] = fields.as_slice() else {
            return Err(invalid());
        };
        if !is_name(name.as_bytes())
            || !seen.insert(name)
            || selected.len() == MAX_QUESTIONS
        {
            return Err(invalid());
        }
        let op = match operation {
            "add" => Operation::Add,
            "sub" => Operation::Sub,
            _ => return Err(invalid()),
        };
        selected.push(Request {
            name,
            op,
            left: left.parse().map_err(|_| invalid())?,
            right: right.parse().map_err(|_| invalid())?,
            result: result.parse().map_err(|_| invalid())?,
        });
    }
    if selected.is_empty() {
        return Err("receiver requests are empty".into());
    }
    Ok(selected)
}

// verus-boundary 2fbd2dc72e9059bcbf208b5b33fc5a8b87f070502a113254dde9b50d249639de 显示已证解析器的物理行号及拒绝原因。
fn source_error(Error { line, problem }: Error) -> String {
    match problem {
        Problem::Empty => "receiver source has no arithmetic rows".into(),
        Problem::Size => "receiver source exceeds 524288 bytes".into(),
        Problem::Limit => format!("receiver source row limit on line {line}"),
        Problem::Operation => format!("unsupported receiver operation on line {line}"),
        Problem::Operand(slot) => format!("invalid receiver operand {slot} on line {line}"),
        Problem::Reference(slot) => format!("invalid receiver reference at operand {slot} on line {line}"),
        Problem::Extra => format!("extra receiver operand on line {line}"),
        Problem::Padding => format!("receiver operand 3 must be literal zero on line {line}"),
        Problem::TransitionDomain => format!("invalid transition on line {line}"),
        Problem::ComponentDomain => format!("invalid component on line {line}"),
        Problem::CrtDomain => format!("invalid CRT residues on line {line}"),
        Problem::TickDomain => format!("zero tick divisor on line {line}"),
        Problem::DivisionDomain => format!("invalid division operand on line {line}"),
        Problem::CountDomain => format!("invalid count operand or padding on line {line}"),
        Problem::FieldDomain => format!("invalid field operand or padding on line {line}"),
        Problem::MatrixPadding => format!("receiver matrix operand 2 must be literal zero on line {line}"),
        Problem::PlaneDomain => format!("invalid six-bit plane on line {line}"),
        Problem::No11Padding => format!("receiver no11 requires literal zero slots on line {line}"),
        Problem::ShiftDistance => format!("receiver shift distance must be below 64 on line {line}"),
        Problem::NegPadding => format!("receiver neg operand 2 must be literal zero on line {line}"),
    }
}

// verus-boundary fd4c328821f9f43de3b7ffc2d8aa313af9127ae4839d264181453371e7a53719 由核验器的行号取诊断用的题名，显示目标文件的首差位置。
fn target_error(error: TargetError, name_at: impl FnOnce(usize) -> String) -> String {
    match error {
        TargetError::InvalidGenesis => "invalid receiver genesis".into(),
        TargetError::Empty => "receiver requests are empty".into(),
        TargetError::Genesis(at) => format!("target MM0 genesis differs at byte {at}"),
        TargetError::Trailing(at) => format!("target MM0 trailing bytes at byte {at}"),
        TargetError::Pair { row, start, error } => {
            let name = name_at(row);
            match error {
                PairError::Name => format!("invalid receiver name on row {row}"),
                PairError::Arithmetic => format!("receiver request {name}: result disagrees with arithmetic"),
                PairError::Difference { witness, at } => {
                    let kind = if witness { "witness" } else { "sound" };
                    format!("target MM0 {name}_{kind} differs at byte {}", start + at)
                }
            }
        }
    }
}

// verus-boundary 572eef5f88ce06260bc85ccca0922eb6c2daeafa88d286759d9df193c58d661f 借用请求名和字段，调用已证的整份目标检查，将错误行和相对位置转成 CLI 诊断。
fn check_requests(genesis: &[u8], selected: &[Request<'_>], target: &[u8]) -> Result<usize, String> {
    let questions: Vec<_> = selected.iter().map(|r| Question {
        name: r.name.as_bytes(), op: r.op, left: r.left, right: r.right, result: r.result,
    }).collect();
    match_target(genesis, &questions, target)
        .map_err(|e| target_error(e, |row| selected[row].name.into()))
}

// verus-boundary 56e3d7554e03734bec37f5ac1e33ed947ff26a3cb3ea24f2bb9d8a5c68c39b78 将接收方字面请求转换后的记录传给 MM0 字节核对入口。
fn check(genesis: &[u8], request_text: &str, target: &[u8]) -> Result<usize, String> {
    check_requests(genesis, &requests(request_text)?, target)
}

// verus-boundary 574c7733e4f4a32d12ea903746a889e81316cdb23eae79cf5eacf61e346080e6 直接转交原始源码、创世规格和完整目标，转换核验错误以便命令行显示。
fn check_o64(genesis: &[u8], source: &str, target: &[u8]) -> Result<usize, String> {
    check_graph(genesis, source.as_bytes(), target).map_err(graph_error)
}

// verus-boundary c466043794e43a454e433ee165d80fee3824ab6ceb54899d56cdac218af8e2cb 按验题器返回的行名和错误位置生成命令行诊断。
fn graph_error(err: GraphError) -> String {
    match err {
        GraphError::Source(e) => source_error(e),
        GraphError::Target(e, rows) => target_error(e, |i| String::from_utf8_lossy(&rows[i].name).into_owned()),
    }
}

// verus-boundary ec7a86865c3d983e6f68b0cadfd424b9e2d5b436d088f6b12ec2f8957f1fbf73 读取指定文件至多 limit + 1 字节，把 I/O 和超量转成独立错误。
fn read(path: &Path, limit: usize) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    File::open(path)
        .and_then(|file| file.take(limit as u64 + 1).read_to_end(&mut bytes))
        .map_err(|err| format!("{}: {err}", path.display()))?;
    if bytes.len() > limit {
        return Err(format!("{}: exceeds {limit} bytes", path.display()));
    }
    Ok(bytes)
}

// verus-boundary 092006639e9b2bb0a50e26e662d7f8e82794e07343b8e9bf45528868f70225a2 OS 参数选择接收方独立的字面请求或图源码，读取有界文件并报告验题退出码。
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let (graph, genesis, selection, target, proof, program) = match args.as_slice() {
        [genesis, selection, target] if genesis != OsStr::new("--o64")
            && genesis != OsStr::new("--verify-o64") && genesis != OsStr::new("--verify-rust") =>
            (false, genesis, selection, target, None, None),
        [flag, genesis, selection, target] if flag == OsStr::new("--o64") =>
            (true, genesis, selection, target, None, None),
        [flag, genesis, selection, target, proof] if flag == OsStr::new("--verify-o64") =>
            (true, genesis, selection, target, Some(proof), None),
        [flag, genesis, selection, target, proof, program] if flag == OsStr::new("--verify-rust") =>
            (true, genesis, selection, target, Some(proof), Some(program)),
        _ => {
            eprintln!("usage: omega64mmx-question [--o64] RECEIVER_GENESIS.mm0 RECEIVER_INPUT TARGET.mm0");
            eprintln!("       omega64mmx-question --verify-o64 RECEIVER_GENESIS.mm0 SOURCE.o64 TARGET.mm0 PROOF.mmb");
            eprintln!("       omega64mmx-question --verify-rust RECEIVER_GENESIS.mm0 SOURCE.o64 TARGET.mm0 PROOF.mmb PROGRAM.rs");
            return ExitCode::from(2);
        }
    };
    let verdict = (|| {
        let genesis = read(Path::new(genesis), SOURCE_LIMIT)?;
        let selection = read(Path::new(selection), SOURCE_LIMIT)?;
        let target = read(Path::new(target), TARGET_LIMIT)?;
        let selection = std::str::from_utf8(&selection).map_err(|e| format!("receiver requests: {e}"))?;
        if let Some(path) = proof {
            let mmb = read(Path::new(path), PROOF_LIMIT)?;
            let (actual, mut reference);
            let rust = if let Some(path) = program {
                actual = read(Path::new(path), PROGRAM_LIMIT)?;
                reference = omega64lang_core::business_runtime::proved_prefix()
                    .map_err(|e| format!("receiver runtime: {e}"))?.into_bytes();
                reference.extend_from_slice(omega64lang_core::business_render::ENTRY);
                Some((actual.as_slice(), reference.as_slice()))
            } else {
                None
            };
            joint::verify(&genesis, selection.as_bytes(), &target, &mmb, rust).map_err(|e| match e {
                joint::Failure::Question(e) => graph_error(e),
                joint::Failure::Layout(e) => format!("layout rejected at row {}: {:?}", e.row, e.problem),
                joint::Failure::Proof(e) => format!("MM0 proof rejected: {e}"),
                joint::Failure::Rust(e) => format!("Rust program rejected: {e:?}"),
                joint::Failure::Count => "MM0 theorem count disagrees with receiver".into(),
            })
        } else if graph {
            check_o64(&genesis, selection, &target)
        } else {
            check(&genesis, selection, &target)
        }
    })();
    match verdict {
        Ok(count) => {
            let action = if program.is_some() {
                "verified Rust bytes and MMB and bound"
            } else if proof.is_some() {
                "verified MMB and bound"
            } else {
                "bound"
            };
            println!("{action} {count} receiver arithmetic questions and {} MM0 theorems", 2 * count);
            ExitCode::SUCCESS
        }
        Err(reason) => {
            eprintln!("{reason}");
            ExitCode::FAILURE
        }
    }
}
// The old native K3 cases now enter through the receiver's graph and the two
// MM0 declarations. Generate the expected cells independently of columns().
#[test]
fn native_k3_preserves_six_rejection_families() {
    use omega64mm0_core::GENESIS;
    use omega64mmx_core::arithmetic_source::check_rows;
    fn pair(name: &str, sub: bool, x: u64, y: u64, witness: u64, answer: u64) -> String {
        let premise = " ok".repeat(64);
        let mut text = String::new();
        for (kind, op, value) in [
            ("witness", "sum", witness),
            ("sound", if sub { "sub" } else { "add" }, answer),
        ] {
            write!(text, "theorem {name}_{kind}: $ board{premise} $ > $ board").unwrap();
            let mut flag = 0;
            for i in 0..64 {
                let a = x >> i & 1;
                let b = y >> i & 1;
                let out = if sub { a < b + flag } else { a + b + flag >= 2 };
                write!(text, " ( {op}{a}{b}{flag}").unwrap();
                let bit = value >> i & 1;
                let (width, selected) = if kind == "witness" { (2, bit) } else { (4, 2 * bit + out as u64) };
                for slot in 0..width {
                    text.push_str(if slot == selected { " ok" } else { " bad" });
                }
                text.push_str(" )");
                flag = out as u64;
            }
            text.push_str(" $;\n");
        }
        text
    }
    let mut totals = [0; 6];
    let mut third_rows = BTreeSet::new();
    let genesis = std::str::from_utf8(GENESIS).unwrap();
    for s in 0..64u64 {
        let first_name = format!("row0op22ref0x{s}y0z0");
        let first = pair(&first_name, false, s, 0, s, s);
        let second = pair("row1op22ref0x64y0z0", false, 64, 0, 64, 64);
        let third = pair(&format!("row2op22ref0x0y{s}z0"), false, 0, s, s, s);
        // Every mutation preserves this entire row. Distinct seeds therefore
        // have disjoint sets of targets and can be deduplicated separately.
        assert!(third_rows.insert(third.clone()));
        let head = format!("{genesis}{first}{second}{third}");
        let name = "row3op22ref3x0y1z0";
        let sum = s + 64;
        let last = pair(name, false, s, 64, sum, sum);
        let good = format!("{head}{last}");
        let source = format!("plus {s} 0 0\nplus 64 0 0\nplus 0 {s} 0\nplus $0 $1 0\n");
        let check = |src: &str, target: &str| check_rows(GENESIS, src.as_bytes(), target.as_bytes());
        let rows = check(&source, &good).unwrap();
        assert_eq!(rows.len(), 4);
        assert_eq!(rows[3].result, sum);
        let mut seen = BTreeSet::new();
        let mut reject = |family: usize, src: &str, target: String| {
            let suffix = target.strip_prefix(genesis).unwrap();
            assert_eq!(suffix.lines().count(), 8);
            assert_eq!(suffix.lines().skip(4).take(2).collect::<Vec<_>>(), third.lines().collect::<Vec<_>>());
            let first_diff = good.bytes().zip(target.bytes()).position(|(a, b)| a != b).unwrap();
            let row = if family == 0 { 0 } else { 3 };
            let offset = if row == 0 { genesis.len() } else { head.len() };
            let err = check(src, &target).unwrap_err();
            if family == 1 {
                assert!(matches!(err, GraphError::Source(Error { line: 4, problem: Problem::Reference(1) })));
                assert_eq!(first_diff, offset + "theorem row3op22ref3x".len());
            } else {
                let GraphError::Target(actual, _) = err else { panic!("wrong layer for seed {s}") };
                assert_eq!(actual, TargetError::Pair {
                    row, start: offset,
                    error: PairError::Difference { witness: true, at: first_diff - offset },
                }, "seed {s}, family {family}");
            }
            assert!(seen.insert(suffix.to_owned()), "duplicate seed {s}, family {family}");
            totals[family] += 1;
        };
        for b in 0..64 {
            let flip = 1u64 << b;
            let changed = format!("row0op22ref0x{}y0z0", s ^ flip);
            reject(0, &source, good.replace(&first_name, &changed));
            let forward = 3 + b;
            let bad_source = source.replace("$0", &format!("${forward}"));
            let bad_name = format!("row3op22ref3x{forward}y1z0");
            reject(1, &bad_source, good.replace(name, &bad_name));

            // A matching forged answer and witness must fail the arithmetic
            // itself, even when the request also names that wrong answer.
            let false_sum = sum ^ flip;
            let forged = format!("{head}{}", pair(name, false, s, 64, false_sum, false_sum));
            let mut qs: Vec<_> = rows.iter().map(|r| Question {
                name: &r.name, op: r.op, left: r.left, right: r.right, result: r.result,
            }).collect();
            qs[3].result = false_sum;
            assert_eq!(match_target(GENESIS, &qs, forged.as_bytes()), Err(TargetError::Pair {
                row: 3, start: head.len(), error: PairError::Arithmetic,
            }));
            reject(2, &source, forged);
            let wrong = sum ^ flip ^ flip.rotate_left(1);
            let altered = pair(name, false, s, 64, wrong, sum);
            assert_eq!(altered.lines().nth(1), last.lines().nth(1));
            let first_changed = last.split("( sum").zip(altered.split("( sum")).position(|(a,b)| a != b);
            assert_eq!(first_changed, Some(if b == 63 { 1 } else { b as usize + 1 }));
            reject(3, &source, format!("{head}{altered}"));
        }
        let rewire = good.replace(name, "row3op22ref3x2y1z0");
        assert_eq!(check(&source.replace("$0", "$2"), &rewire).unwrap()[3].result, sum);
        reject(4, &source, rewire);
        let diff = s.wrapping_sub(64);
        let minus = pair("row3op24ref3x0y1z0", true, s, 64, diff, diff);
        let other = format!("{head}{minus}");
        assert_eq!(check(&source.replace("plus $0", "minus $0"), &other).unwrap()[3].result, diff);
        reject(5, &source, other);
        assert_eq!(seen.len(), 258);
    }
    assert_eq!(third_rows.len(), 64);
    assert_eq!(totals, [4096, 4096, 4096, 4096, 64, 64]);
}

#[test]
fn all_columns_are_bound_to_the_original_request() {
    let genesis = b"fixed genesis\n";
    let request = "zero add 0 0 0";
    // A 64-column all-zero addition has initial flag zero and never carries.
    let board = " ok".repeat(64);
    let witness = " ( sum000 ok bad )".repeat(64);
    let sound = " ( add000 ok bad bad bad )".repeat(64);
    let target = format!(
        "fixed genesis\ntheorem zero_witness: $ board{board} $ > $ board{witness} $;\n\
         theorem zero_sound: $ board{board} $ > $ board{sound} $;\n"
    );
    assert_eq!(check(genesis, request, target.as_bytes()), Ok(1));
    for changed in [
        target.replacen("add000 ok bad bad bad", "add000 ok ok bad bad", 1),
        target.replacen("add000 ok bad bad bad", "add001 bad bad ok bad", 1),
        target.replacen("add000 ok bad bad bad", "add000 bad ok bad bad", 1),
        target.replacen("sum000 ok bad", "sum000 bad ok", 1),
        target.replacen("add000 ok bad bad bad", "sub000 ok bad bad bad", 1),
        format!("{target}\n"),
    ] {
        assert!(check(genesis, request, changed.as_bytes()).is_err(), "{changed}");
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
    let request = "a add 0 0 0\nb sub 0 0 0";
    let target = format!("fixed genesis\n{a}{b}");
    assert_eq!(check(genesis, request, target.as_bytes()), Ok(2));
    assert!(check(genesis, request, format!("fixed genesis\n{b}{a}").as_bytes()).is_err());
    assert!(check(genesis, request, &target.as_bytes()[..target.len() - 1]).is_err());
    assert!(check(b"different genesis\n", request, target.as_bytes()).is_err());
    assert!(check(genesis, "a add 0 0 1\nb sub 0 0 0", target.as_bytes()).is_err());
    assert!(check(genesis, "a add 0 0 0\na sub 0 0 0", target.as_bytes()).is_err());
}

#[test]
fn receiver_smoke_requests_have_consistent_words() {
    let selected = requests(include_str!("../../../../spec/arithmetic.requests")).unwrap();
    assert_eq!(selected.len(), 4);
    for Request { op, left, right, result, .. } in selected {
        assert!(columns(op, left, right, result).is_some());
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
    assert_eq!(check_o64(genesis, source, target.as_bytes()), Ok(3));
    let error = check_o64(
        genesis, "plus 0 0 0\nplus 0 0 0\nplus $1 $0 0", target.as_bytes(),
    ).unwrap_err();
    assert!(error.contains("row2op22ref3x1y0z0_witness"), "{error}");
}

#[test]
fn graph_keeps_physical_lines_and_semantic_slots_distinct() {
    let input = "# heading\r\n\nplus\t0xFFFFffffFFFFffff\x0c01 0 # wraps\r\n\
                 minus $00 1 0\nneg $1 0 0";
    let rows = omega64mmx_core::arithmetic_source::parse(input.as_bytes()).unwrap();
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
    for (source, message) in [
        ("# comment\n\nplus $0 0 0", "reference at operand 1 on line 3"),
        ("plus 0 0 0\nminus 1 $2 0", "reference at operand 2 on line 2"),
        ("plus 0 0 0\nneg 0 $0 0", "neg operand 2 must be literal zero"),
        ("plus 0 0 0\nplus 0 0 $0", "operand 3 must be literal zero"),
        ("plus 0 0 1", "operand 3 must be literal zero"),
        ("plus +1 0 0", "invalid receiver operand 1"),
        ("plus 0x10000000000000000 0 0", "invalid receiver operand 1"),
        ("plus 0 0 0\nneg 1 1 0 extra\n", "neg operand 2 must be literal zero on line 2"),
        ("neg 1 1 bad", "neg operand 2 must be literal zero on line 1"),
        ("crt 1 3 5", "invalid CRT residues on line 1"),
        ("crt 1 3 $0", "reference at operand 3 on line 1"),
        ("plus 0 0 1 extra", "operand 3 must be literal zero on line 1"),
        ("plus 0 0 0 0", "extra receiver operand"),
        ("# empty", "no arithmetic rows"),
    ] {
        let error = check_o64(b"fixed\n", source, b"").unwrap_err();
        assert!(error.contains(message), "{error}");
    }
    let source = "plus 0 0 0\n".repeat(MAX_QUESTIONS);
    assert_eq!(omega64mmx_core::arithmetic_source::parse(source.as_bytes()).unwrap().len(), MAX_QUESTIONS);
    let Err(error) = check_o64(b"fixed\n", &(source + "plus 0 0 0"), b"") else { panic!("accepted extra row") };
    assert!(error.contains("line 4097"), "{error}");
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
    assert_eq!(check_o64(GENESIS, source, &target), Ok(1));
    assert!(matches!(joint::verify(GENESIS, source.as_bytes(), &target, b"", None), Err(joint::Failure::Proof(_))));
    assert!(matches!(joint::verify(GENESIS, b"minus 0 0 0", &target, b"", None), Err(joint::Failure::Question(_))));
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
        assert_eq!(check_o64(GENESIS, source, target.as_bytes()), Ok(2));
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
    assert_eq!(check_o64(GENESIS, source, target.as_bytes()), Ok(2));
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
        assert_eq!(check_o64(GENESIS, &source, target.as_bytes()), Ok(2));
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
    assert_eq!(check_o64(GENESIS, source, target.as_bytes()), Ok(2));
    for mode in [None, Some((&b""[..], &b""[..]))] {
        assert!(matches!(
            joint::verify(GENESIS, source.as_bytes(), target.as_bytes(), b"", mode),
            Err(joint::Failure::Layout(ViewError { row: 1, problem: ViewProblem::Layout(1) }))
        ));
    }
}
