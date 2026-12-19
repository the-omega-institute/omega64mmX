#![forbid(unsafe_code)]
use omega64mm0_core::{text::Expected,reader::Cursor};
use std::{io::Read,path::Path,process::ExitCode};

// verus-boundary 6e07e184c06ccc99780e239bccce221f7b136494b26a5090948d8d06a97b5a36 Read at most one byte past the file limit to distinguish excess input from EOF.
fn read(path:&Path,max:u64)->Option<Vec<u8>> {
    let mut data=Vec::new();
    std::fs::File::open(path).ok()?.take(max+1).read_to_end(&mut data).ok()?;
    (data.len() as u64<=max).then_some(data)
}

// verus-boundary 2a5a9f1e23a7a082f701bff060b8ca045d5eeadc0ad3833f1dc173ccc59f98ba Reconstruct a candidate expression. The checked receiver binds it back to the original bytes.
fn expr(b:&str)->String {
    let t=b.trim();
    if t.contains(' ') {format!("( {t} )")} else {t.into()}
}

// verus-boundary 516ce7336ae7feefa578c91c5c8b99304e776b47b4763d308177d53a74413057 Decode the complete UTF-8 source and borrow candidate slices. Only consume can accept the original target with these slices.
pub(crate) fn verify(src:&[u8],target:&str,mmb:&[u8],program:&[u8])
    -> Option<Result<usize, receive::Rejection>> {
    let Ok(source)=std::str::from_utf8(src) else {return Some(Err(receive::Rejection::Source))};
    let mut names=vec![Cursor(b"ok"),Cursor(b"bad"),Cursor(b"board")];
    let mut labels=Vec::new();
    let mut defs=Vec::new();
    let mut statements=Vec::new();
    let mut hyp=None;
    for line in target.lines().skip(5) {
        let mut it=line.split('$');
        let prefix=it.next()?;
        if let Some(rest)=prefix.strip_prefix("def ") {
            if defs.len()>=126 || !labels.is_empty() {return None;}
            names.push(Cursor(rest.split_once(' ')?.0.as_bytes()));
            defs.push(expr(it.next()?));
        } else {
            if labels.len()>=8192 {return None;}
            let name=prefix.strip_prefix("theorem ")?.split_once(':')?.0;
            labels.push(Cursor(name.as_bytes()));
            let premise=it.next()?;
            if hyp.is_some_and(|old|old!=premise) {return None;}
            hyp=Some(premise);
            statements.push(expr(it.nth(1)?));
        }
    }
    let hyp=expr(hyp?);
    let bodies=defs.iter().map(|d|Cursor(d.as_bytes())).collect::<Vec<_>>();
    let rows=statements.iter().map(|d|Cursor(d.as_bytes())).collect::<Vec<_>>();
    let t=Expected{source:Cursor(target.as_bytes()),names:&names,bodies:&bodies,rows:&rows,labels:&labels,hyp:Cursor(hyp.as_bytes())};
    Some(receive::consume(source,t,mmb,program).map(|()| rows.len()))
}

// verus-boundary 18f72a593e671edc7ece4b6d38a230a048f6539f25ad9415cac4495b8079704f Acquire the five files and check the supplied genesis against the pinned byte string.
fn run()->Option<usize>{
    let files=std::env::args_os().skip(1).collect::<Vec<_>>();
    let [genesis,src,target,mmb,program]=files.as_slice() else {return None};
    let genesis=read(genesis.as_ref(),512*1024)?;
    if genesis!=omega64mm0_core::GENESIS {return None;}
    let src=read(src.as_ref(),512*1024)?;
    let target=read(target.as_ref(),16*1024*1024)?;
    let mmb=read(mmb.as_ref(),32*1024*1024)?;
    let program=read(program.as_ref(),16*1024*1024)?;
    match verify(&src,std::str::from_utf8(&target).ok()?,&mmb,&program)? {
        Ok(count) => Some(count),
        Err(reason) => {
            eprintln!("receiver rejected {reason:?}");
            None
        }
    }
}

// verus-boundary fc24963192cacf8943a1f6eac2388b5d2b9fbfaba25ca301ffe39e35fd21d960 Report the receiver decision and set the process exit code.
fn main()->ExitCode{
    match run() {
        Some(n) => {
            println!("verified {} source rows, {n} MM0 theorems and Rust source",n/2);
            ExitCode::SUCCESS
        }
        None => {
            eprintln!("source, MM0, MMB or Rust binding rejected");
            ExitCode::FAILURE
        }
    }
}
