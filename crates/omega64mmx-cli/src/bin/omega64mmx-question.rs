#![forbid(unsafe_code)]

use omega64mmx_core::arithmetic_question::{columns, Column, Operation};
use omega64mmx_core::mismatch;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::process::ExitCode;

const SOURCE_LIMIT: usize = 512 * 1024;
const TARGET_LIMIT: usize = 16 * 1024 * 1024;
const MAX_QUESTIONS: usize = 4096;

struct Request<'a> {
    name: &'a str,
    op: Operation,
    left: u64,
    right: u64,
    result: u64,
}

// verus-boundary bd62f434afafffa26c773cbda9cda4ce7919d3032a6ce1a12cc3f3e94bade166 将接收端控制的行转换为有序算术请求，拒绝非法名称、重复名称与超额输入。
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

// verus-boundary bdd3b3582a6ffbe2e164e7563c98a8638d8133757b83931abd7f9d3d4ceee615 按接收端顺序重建协议行，将原始候选字节送给已证首差比较器，报告第一个失败位置。
fn check(genesis: &[u8], request_text: &str, target: &[u8]) -> Result<usize, String> {
    if genesis.is_empty() || !genesis.ends_with(b"\n") {
        return Err("invalid receiver genesis".into());
    }
    let selected = requests(request_text)?;
    let mut offset = genesis.len().min(target.len());
    if let Some(at) = mismatch(genesis, &target[..offset]) {
        return Err(format!("target MM0 genesis differs at byte {at}"));
    }
    for &Request { name, op, left, right, result } in &selected {
        let trace = columns(op, left, right, result)
            .ok_or_else(|| format!("receiver request {name}: result disagrees with arithmetic"))?;
        for witness in [true, false] {
            let line = write_theorem(name, op, &trace, witness);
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

// verus-boundary 7b5e47c1966ad0abc0a56e6e1edef6d110d2914e666b3782a3ea6b8a857af683 OS 参数区分接收端自有的 genesis 和请求文件与提交的目标，报告验题退出码。
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [genesis, selection, target] = args.as_slice() else {
        eprintln!("usage: omega64mmx-question RECEIVER_GENESIS.mm0 RECEIVER_REQUESTS TARGET.mm0");
        return ExitCode::from(2);
    };
    let verdict = (|| {
        let genesis = read(Path::new(genesis), SOURCE_LIMIT)?;
        let selection = read(Path::new(selection), SOURCE_LIMIT)?;
        let target = read(Path::new(target), TARGET_LIMIT)?;
        let selection = std::str::from_utf8(&selection).map_err(|e| format!("receiver requests: {e}"))?;
        check(&genesis, selection, &target)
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
