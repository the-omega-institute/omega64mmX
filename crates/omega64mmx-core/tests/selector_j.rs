//! Independent selector requirements; parse() is the actual receiver source parser.
use omega64mmx_core::arithmetic_source::parse;

fn check(source: &str, goals: &str) -> Vec<u64> {
    let rows = parse(source.as_bytes()).expect("legal native 33-operation source");
    let expected = goals.lines().map(|line| {
        line.split_whitespace().skip(1).map(|w| w.parse::<u64>().unwrap()).collect::<Vec<_>>()
    }).collect::<Vec<_>>();
    assert_eq!(rows.len(), expected.len());
    for (row, words) in rows.iter().zip(expected) {
        assert_eq!([row.left,row.right,row.third,row.result], words.as_slice());
    }
    rows.iter().map(|r|r.result).collect()
}

#[test]
fn native_ordered_selector_full_word64_contracts() {
    for (source,goal,inverse,roundtrip,b) in [
        (include_str!("../../../tests/selector-j-forward.o64"),include_str!("../../../tests/selector-j-forward.goal"),false,false,65),
        (include_str!("../../../tests/selector-j-inverse.o64"),include_str!("../../../tests/selector-j-inverse.goal"),true,false,65),
        (include_str!("../../../tests/selector-j-forward-inverse.o64"),include_str!("../../../tests/selector-j-forward-inverse.goal"),false,true,65),
        (include_str!("../../../tests/selector-j-inverse-forward.o64"),include_str!("../../../tests/selector-j-inverse-forward.goal"),true,true,65),
        (include_str!("../../../tests/selector-j-full-forward.o64"),include_str!("../../../tests/selector-j-full-forward.goal"),false,false,4096),
        (include_str!("../../../tests/selector-j-full-inverse.o64"),include_str!("../../../tests/selector-j-full-inverse.goal"),true,false,4096),
        (include_str!("../../../tests/selector-j-full-forward-inverse.o64"),include_str!("../../../tests/selector-j-full-forward-inverse.goal"),false,true,4096),
        (include_str!("../../../tests/selector-j-full-inverse-forward.o64"),include_str!("../../../tests/selector-j-full-inverse-forward.goal"),true,true,4096),
    ] {
        let words=check(source,goal);
        let old=&words[..67];
        let output=&words[words.len()-67..];
        if roundtrip {assert_eq!(output,old);continue;}
        let w=if inverse {(old[66].wrapping_sub(1))&8191}else{old[66]};
        let p=w%b; let k=p%64; let j=(p/64) as usize;
        let a=(old[1]>>1)&1; let r=(old[2+j]>>k)&1;
        let mut expected=old.to_vec();
        expected[1]^=(a^r^u64::from(!inverse))<<1;
        expected[2+j]^=(a^r^u64::from(inverse))<<k;
        expected[66]=if inverse {w}else{(w+1)&8191};
        assert_eq!(output,expected);
        // All bits outside the selected slots, including noncanonical padding,
        // inactive bath words and the dirty high tail of bath word 1 survive.
        assert_eq!(output[0],old[0]);
        assert_eq!(output[1]&!2,old[1]&!2);
        for n in 0..64 {
            let mask=if n==j {!(1<<k)}else{u64::MAX};
            assert_eq!(output[n+2]&mask,old[n+2]&mask);
        }
    }
}

#[test]
fn all_four_laws_emit_old_selector_independently_of_response() {
    let source=include_str!("../../../tests/selector-j-equal-outgoing.o64");
    let goal=include_str!("../../../tests/selector-j-equal-outgoing.goal");
    let words=check(source,goal);
    // Each law occupies 63 rows: A,r,world then two 30-row word-level J controls.
    for h in 0..4 {
        for j in 0..2 {
            let begin=63*h+3+30*j;
            assert_eq!(words[begin+25],(h>>j) as u64&1);
            assert_eq!(words[begin+26],0);
            assert_eq!(words[begin+27],1);
            assert_eq!(words[begin+28],1);
            assert_eq!(words[begin+29],0);
        }
    }
}
