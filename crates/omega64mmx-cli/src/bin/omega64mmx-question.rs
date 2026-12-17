#![forbid(unsafe_code)]

use omega64mmx_core::arithmetic_question::{columns, evaluate, Column, GraphOp, Operand, Operation};
use omega64mmx_core::mismatch;
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::process::ExitCode;

const SOURCE_LIMIT: usize = 512 * 1024;
const TARGET_LIMIT: usize = 16 * 1024 * 1024;
const MAX_QUESTIONS: usize = 4096;

struct Request<'a> {
    name: Cow<'a, str>,
    op: Operation,
    left: u64,
    right: u64,
    result: u64,
}

// verus-boundary 8b291d5cee2ddae4243e775f6ac0c823d99216cf3a7c35a014889b820c49b557 将接收端控制的行转换为有序算术请求，拒绝非法名称、重复名称与超额输入。
fn requests(text: &str) -> Result<Vec<Request<'_>>, String> {
    let mut seen = BTreeSet::new();
    let mut selected = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        let invalid = || format!("invalid receiver request on line {}", index + 1);
        let &[name, operation, left, right, result] = fields.as_slice() else {
            return Err(invalid());
        };
        if !name.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
            || !name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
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
            name: Cow::Borrowed(name),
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

// verus-boundary 26085fe74000469d044b487e16b8c010784e28e7ddf0b3137c9e54c85ed706fe 解析接收端槽中的十进制引用、十进制字面量或十六进制字面量。
fn graph_operand(text: &str) -> Option<Operand> {
    let (digits, radix, reference) = if let Some(digits) = text.strip_prefix('$') {
        (digits, 10, true)
    } else if let Some(digits) = text.strip_prefix("0x") {
        (digits, 16, false)
    } else {
        (text, 10, false)
    };
    if !digits.bytes().all(|byte| byte.is_ascii_digit() || (radix == 16 && byte.is_ascii_hexdigit())) {
        return None;
    }
    let word = u64::from_str_radix(digits, radix).ok()?;
    Some(if reference { Operand::Prior(word) } else { Operand::Literal(word) })
}

// verus-boundary a8ec9fe4c70869f599c563af5bef8239d8cb64c2e852a37e203a1959ebbf63e9 从独立源码提取原槽和引用标志，将已解析的操作数送给已证求值函数，保留物理行的诊断。
fn graph_requests(source: &str) -> Result<Vec<Request<'_>>, String> {
    let mut selected = Vec::new();
    let mut prior = Vec::new();
    for (index, line) in source.lines().enumerate() {
        let code = line.split('#').next().unwrap_or_default();
        let mut fields = code.split_ascii_whitespace();
        let Some(mnemonic) = fields.next() else { continue };
        let row = selected.len();
        let line = index + 1;
        if row == MAX_QUESTIONS {
            return Err(format!("receiver source row limit on line {line}"));
        }
        let (op, opcode) = match mnemonic {
            "plus" => (GraphOp::Plus, 22),
            "minus" => (GraphOp::Minus, 24),
            "neg" => (GraphOp::Neg, 32),
            _ => return Err(format!("unsupported receiver operation on line {line}")),
        };
        let mut slots = [Operand::Literal(0); 3];
        let mut raw = [0; 3];
        let mut refs = 0;
        for (slot, operand) in slots.iter_mut().enumerate() {
            let word = fields.next().and_then(graph_operand)
                .ok_or_else(|| format!("invalid receiver operand {} on line {line}", slot + 1))?;
            let (reference, original) = word.raw();
            if reference {
                if original >= row as u64 {
                    return Err(format!("invalid receiver reference at operand {} on line {line}", slot + 1));
                }
                refs |= 1 << slot;
            }
            raw[slot] = original;
            *operand = word;
        }
        if fields.next().is_some() {
            return Err(format!("extra receiver operand on line {line}"));
        }
        if !matches!(slots[2], Operand::Literal(0)) {
            return Err(format!("receiver operand 3 must be literal zero on line {line}"));
        }
        let value = evaluate(op, slots[0], slots[1], &prior)
            .ok_or_else(|| format!("receiver neg operand 2 must be literal zero on line {line}"))?;
        let [x, y, z] = raw;
        selected.push(Request {
            name: Cow::Owned(format!("row{row}op{opcode}ref{refs}x{x}y{y}z{z}")),
            op: value.operation,
            left: value.left,
            right: value.right,
            result: value.result,
        });
        prior.push(value.result);
    }
    if selected.is_empty() {
        return Err("receiver source has no arithmetic rows".into());
    }
    Ok(selected)
}

// verus-boundary e825309c711521605c5fb5c63e64583d1b22b3f91ce59a534986432f62abdb9e 将已证列的输入位与选中槽投影成规范 MM0 行，前提固定为六十四个字面 ok。
fn write_theorem(name: &str, op: Operation, trace: &[Column], witness: bool) -> String {
    let (suffix, family) = if witness {
        ("witness", "sum")
    } else {
        ("sound", if op == Operation::Add { "add" } else { "sub" })
    };
    let mut line = format!("theorem {name}_{suffix}: $ board");
    for _ in 0..64 {
        line.push_str(" ok");
    }
    line.push_str(" $ > $ board");
    for c in trace {
        write!(line, " ( {family}{}{}{}", u8::from(c.left), u8::from(c.right), u8::from(c.incoming))
            .unwrap();
        let selected = c.selected_slot(witness);
        let slots = if witness { 2 } else { 4 };
        for slot in 0..slots {
            line.push_str(if slot == selected { " ok" } else { " bad" });
        }
        line.push_str(" )");
    }
    line.push_str(" $;\n");
    line
}

// verus-boundary e4461104b5f981b327fc5df65016d7a201d21aaf32c0ce4e9cb9f0d3dffa0cde 按接收端顺序重建协议行，将原始候选字节送给已证首差比较器，报告第一个失败位置。
fn check_requests(genesis: &[u8], selected: &[Request<'_>], target: &[u8]) -> Result<usize, String> {
    if genesis.is_empty() || !genesis.ends_with(b"\n") {
        return Err("invalid receiver genesis".into());
    }
    let mut offset = genesis.len().min(target.len());
    if let Some(at) = mismatch(genesis, &target[..offset]) {
        return Err(format!("target MM0 genesis differs at byte {at}"));
    }
    for Request { name, op, left, right, result } in selected {
        let trace = columns(*op, *left, *right, *result)
            .ok_or_else(|| format!("receiver request {name}: result disagrees with arithmetic"))?;
        for witness in [true, false] {
            let line = write_theorem(name, *op, &trace, witness);
            let end = offset + line.len().min(target.len() - offset);
            if let Some(at) = mismatch(line.as_bytes(), &target[offset..end]) {
                let kind = if witness { "witness" } else { "sound" };
                return Err(format!("target MM0 {name}_{kind} differs at byte {}", offset + at));
            }
            offset = end;
        }
    }
    if offset != target.len() {
        return Err(format!("target MM0 trailing bytes at byte {offset}"));
    }
    Ok(selected.len())
}

// verus-boundary 56e3d7554e03734bec37f5ac1e33ed947ff26a3cb3ea24f2bb9d8a5c68c39b78 将接收方字面请求转换后的记录传给 MM0 字节核对入口。
fn check(genesis: &[u8], request_text: &str, target: &[u8]) -> Result<usize, String> {
    check_requests(genesis, &requests(request_text)?, target)
}

// verus-boundary 7677f8a7f7560e9dd36bc4bc894478dade8c562229a7ec48e3acfdf79fd652f9 将接收方图源码转换后的记录传给同一个 MM0 字节核对入口。
fn check_o64(genesis: &[u8], source: &str, target: &[u8]) -> Result<usize, String> {
    check_requests(genesis, &graph_requests(source)?, target)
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

// verus-boundary 4d14d7c5531393aca52f0cec24091a604fad825593c76a823d315fb097c2de3c OS 参数选择接收方独立的字面请求或图源码，读取有界文件并报告验题退出码。
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let (graph, genesis, selection, target) = match args.as_slice() {
        [genesis, selection, target] if genesis != OsStr::new("--o64") =>
            (false, genesis, selection, target),
        [flag, genesis, selection, target] if flag == OsStr::new("--o64") =>
            (true, genesis, selection, target),
        _ => {
            eprintln!("usage: omega64mmx-question [--o64] RECEIVER_GENESIS.mm0 RECEIVER_INPUT TARGET.mm0");
            return ExitCode::from(2);
        }
    };
    let verdict = (|| {
        let genesis = read(Path::new(genesis), SOURCE_LIMIT)?;
        let selection = read(Path::new(selection), SOURCE_LIMIT)?;
        let target = read(Path::new(target), TARGET_LIMIT)?;
        let selection = std::str::from_utf8(&selection).map_err(|e| format!("receiver requests: {e}"))?;
        if graph {
            check_o64(&genesis, selection, &target)
        } else {
            check(&genesis, selection, &target)
        }
    })();
    match verdict {
        Ok(count) => {
            println!("bound {count} receiver arithmetic questions and {} MM0 theorems", 2 * count);
            ExitCode::SUCCESS
        }
        Err(reason) => {
            eprintln!("{reason}");
            ExitCode::FAILURE
        }
    }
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
    let rows = graph_requests(input).unwrap();
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[0].name, "row0op22ref0x18446744073709551615y1z0");
    assert_eq!(rows[0].result, 0);
    assert_eq!(rows[1].name, "row1op24ref1x0y1z0");
    assert_eq!(rows[1].result, u64::MAX);
    assert_eq!(rows[2].name, "row2op32ref1x1y0z0");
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
        ("plus 0 0 0 0", "extra receiver operand"),
        ("# empty", "no arithmetic rows"),
    ] {
        let Err(error) = graph_requests(source) else { panic!("accepted {source}") };
        assert!(error.contains(message), "{error}");
    }
    let source = "plus 0 0 0\n".repeat(MAX_QUESTIONS);
    assert_eq!(graph_requests(&source).unwrap().len(), MAX_QUESTIONS);
    let Err(error) = graph_requests(&(source + "plus 0 0 0")) else { panic!("accepted extra row") };
    assert!(error.contains("line 4097"), "{error}");
}
