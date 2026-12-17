use std::{
    fs,
    io::{self, Write},
    path::Path,
};

// Generate the receiver's inputs independently of the compiler.
// verus-boundary 93883f006d9289a572b6a9562d986a08554dc7483ab90a721b67b87b6954ee5b Constructs finite workload files and observations for the producer from independently enumerated fixtures. File operations and enumeration remain outside the verified core.
pub(super) fn write(dir: &Path) -> io::Result<()> {
    let mut source = fs::File::create_new(dir.join("finite.o64"))?;
    let mut goal = fs::File::create_new(dir.join("finite.goal"))?;
    for mask in 0u64..64 {
        for value in 0u64..64 {
            if value & !mask != 0 {
                continue;
            }
            let word = (0..64)
                .filter(|w| w & mask == value)
                .fold(0u64, |m, w| m | (1 << w));
            writeln!(source, "plane {mask} {value} 0")?;
            writeln!(goal, "plane {mask} {value} 0 {word}")?;
        }
    }
    for i in 0..60 {
        let row = format!("crt {} {} {}", i % 3, i % 4, i % 5);
        writeln!(source, "{row}")?;
        writeln!(goal, "{row} {i}")?;
    }
    for n in 2..=64 {
        for d in 1..n {
            let (mut a, mut b, mut steps) = (n, d, 0);
            while b != 0 {
                (a, b) = (b, a % b);
                steps += 1;
            }
            writeln!(source, "tick {n} {d} 0")?;
            writeln!(goal, "tick {n} {d} 0 {steps}")?;
        }
    }
    for w in 0..64 {
        let (g, p) = (w % 8, w / 8);
        let addr = (g ^ p) * 8 + g;
        writeln!(source, "cell {g} {p} 0")?;
        writeln!(goal, "cell {g} {p} 0 {addr}")?;
        writeln!(source, "shadow {w} 0 0")?;
        writeln!(goal, "shadow {w} 0 0 {}", 8 * p)?;
    }
    for i in 0..6 {
        let unit = 1024u64.pow(i);
        let mut src = fs::File::create_new(dir.join(format!("lane{i}.o64")))?;
        let mut dst = fs::File::create_new(dir.join(format!("lane{i}.goal")))?;
        for x in 0..512 {
            for a in 0..2 {
                for d in 0..2 {
                    let hit = x >= d;
                    let next = if hit { x - d + a } else { x };
                    let args = format!("{} {} {}", x * unit, a * unit, d * unit);
                    // An invalid pair is checked separately, including rejection diagnostics.
                    if next == 512 {
                        continue;
                    }
                    writeln!(src, "hit {args}\nstep {args}")?;
                    writeln!(
                        dst,
                        "hit {args} {}\nstep {args} {}",
                        u64::from(hit),
                        next * unit
                    )?;
                }
            }
        }
        // A miss takes precedence over overflow in another lane.
        let args = format!("{} {unit} {}", 511 * unit, 1024u64.pow((i + 1) % 6));
        writeln!(src, "hit {args}\nstep {args}")?;
        writeln!(dst, "hit {args} 0\nstep {args} {}", 511 * unit)?;
        for (kind, x, add) in [("overflow", 511, unit), ("guard", 512, 0)] {
            for op in ["step", "hit"] {
                let mut file = fs::File::create_new(dir.join(format!("{kind}-{op}-{i}.o64")))?;
                writeln!(file, "{op} {} {add} 0", x * unit)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn complete_input_batches() {
        let dir = std::env::temp_dir().join(format!("omega64-domains-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        write(&dir).unwrap();
        let words = std::fs::read_to_string(dir.join("finite.goal")).unwrap();
        assert_eq!(
            words.lines().filter(|s| s.starts_with("plane ")).count(),
            729
        );
        assert_eq!(words.lines().filter(|s| s.starts_with("crt ")).count(), 60);
        assert_eq!(
            words.lines().filter(|s| s.starts_with("tick ")).count(),
            2016
        );
        assert_eq!(
            words
                .lines()
                .filter(|s| s.ends_with(" 8") && s.starts_with("tick "))
                .collect::<Vec<_>>(),
            ["tick 55 34 0 8"]
        );
        assert!(words.contains("cell 2 7 0 42\n"));
        for i in 0..6 {
            let batch = std::fs::read_to_string(dir.join(format!("lane{i}.goal"))).unwrap();
            assert_eq!(batch.lines().count(), 4096);
            assert!(batch.contains(&format!("step 0 0 {} 0\n", 1u64 << (10 * i))));
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
