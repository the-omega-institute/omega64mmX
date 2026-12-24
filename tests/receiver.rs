#![forbid(unsafe_code)]
mod native;
#[allow(dead_code)]
#[path = "../checks/rows/main.rs"]
mod receiver;

use receive::Rejection;
use std::fs;

struct Delivery {
    target: String,
    proof: Vec<u8>,
    program: Vec<u8>,
}

impl Delivery {
    fn load(seed: u64, variant: &str) -> Self {
        let prefix = format!("native-{seed}-{variant}/program");
        Self {
            target: fs::read_to_string(format!("{prefix}.mm0")).unwrap(),
            proof: fs::read(format!("{prefix}.mmb")).unwrap(),
            program: fs::read(format!("{prefix}.rs")).unwrap(),
        }
    }

    fn check(&self, source: &str, target: &str) -> Result<usize, Rejection> {
        receiver::verify(source.as_bytes(), target, &self.proof, &self.program)
            .expect("malformed test target")
    }
}

// Run once per seed in the generation directory, under the replay limits.
fn main() {
    let seed: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    let original = Delivery::load(seed, "original");
    let rewire = Delivery::load(seed, "rewire");
    let subtract = Delivery::load(seed, "subtract");
    let source = fs::read_to_string(format!("native-{seed}-original.o64")).unwrap();
    if seed == 0 {
        let check = |bytes: &[u8]| {
            receiver::verify(bytes, &original.target, &original.proof, &original.program)
                .expect("unchanged target")
        };
        let valid = [b"# \xe4\xb8\xad\n".as_slice(), source.as_bytes()].concat();
        assert_eq!(check(&valid).unwrap(), 8);
        for comment in [b"# \xff\n".as_slice(), b"# \xe4\xb8\n"] {
            let bad = [comment, source.as_bytes()].concat();
            assert!(matches!(check(&bad), Err(Rejection::Source)));
        }
    }
    let mut control = false;
    let mut observed = [0; 6];
    native::run_seed(seed, |case, src, target| {
        let Some((family, index, first)) = case else {
            assert!(!control);
            assert_eq!(source, src);
            assert_eq!(original.target, target);
            assert_eq!(original.check(src, target).unwrap(), 8);
            control = true;
            return;
        };
        assert!(control);
        assert_eq!(index, observed[family]);
        if family != 1 {
            assert_eq!(src, source);
        }
        let delivery = match family {
            4 => &rewire,
            5 => &subtract,
            _ => &original,
        };
        if family >= 4 {
            assert_eq!(delivery.target, target);
        }
        let error = delivery.check(src, target).unwrap_err();
        assert!(matches!((family, &error),
            (0, Rejection::Name(0)) |
            (1, Rejection::Source) |
            (2 | 3, Rejection::Proof("MMB expression mismatch")) |
            (4 | 5, Rejection::Name(3))
        ), "seed={seed} family={family} index={index} first={first} got {error:?}");
        println!("seed={seed} family={family} index={index} first={first} {error:?}");
        observed[family] += 1;
    });
    assert_eq!(observed, [64, 64, 64, 64, 1, 1]);
}
