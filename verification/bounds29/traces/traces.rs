//! Regenerate the signed prime and prime-power certificates for 176c2.
use rayon::prelude::*;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, io::Write, process::Command};

const Y: u64 = 1 << 26;
const Z: u64 = 1 << 32;
const END: u64 = 1 << 35;
const LOW_HASH: &str = "9117d378f75847881cba81531a9fffc489dd632b38eabee7297fc461b0fa893e";
const BIN_HASH: &str = "be59d3341e1bb9e5d18066716646bd0f6f44ac1eec941900a93b65f72d8761bb";

type Bins = BTreeMap<(u64, u64, u32, bool), i64>;
type Table = [[i64; 29]; 29];

fn power(mut a: u64, mut n: u64, m: u64) -> u64 {
    let mut v = 1;
    while n != 0 {
        if n % 2 != 0 {
            v = v * a % m;
        }
        a = a * a % m;
        n /= 2;
    }
    v
}

// Sum over distinct roots of X² − tX + d modulo 29. Each ordered
// factorization (x,y) gives one root x, even when x = y.
fn table() -> Table {
    let mut out = [[0; 29]; 29];
    for x in 1..29 {
        for y in 1..29 {
            let z = power(x, 26, 29) * y * y * y % 29;
            out[((x + y) % 29) as usize][(x * y % 29) as usize] += match z {
                1 => 12,
                28 => -12,
                _ => match power(z, 7, 29) {
                    1 => -2,
                    28 => 2,
                    _ => 0,
                },
            };
        }
    }
    out
}

// Evaluate the sum of the twelve primitive characters as a polynomial
// in a primitive 28th root, reducing modulo Φ_28(X).
fn audit_table() -> Table {
    let mut chars = [0; 29];
    for k in 0..28 {
        let mut a = [0i64; 28];
        for i in (1..28).step_by(2).filter(|i| i % 7 != 0) {
            a[i * k % 28] += 1;
        }
        for h in (12..28).rev() {
            for j in 1..=6 {
                a[h - 2 * j] += if j % 2 == 1 { a[h] } else { -a[h] };
            }
        }
        assert!(a[1..12].iter().all(|&c| c == 0));
        chars[power(2, k as u64, 29) as usize] = a[0];
    }
    let mut out = [[0; 29]; 29];
    for t in 0u64..29 {
        for d in 1u64..29 {
            for x in 1..29 {
                if (x * x + d) % 29 == t * x % 29 {
                    out[t as usize][d as usize] +=
                        chars[(d.pow(3) * power(x, 23, 29) % 29) as usize];
                }
            }
        }
    }
    out
}

fn seeds() -> Vec<u64> {
    let mut ps: Vec<u64> = vec![];
    for q in 2..=END.isqrt() {
        if !ps.iter().take_while(|&&p| p * p <= q).any(|p| q % p == 0) {
            ps.push(q);
        }
    }
    ps
}

// Strike multiples starting at q². Stride must be 1, 2, 29 or 58,
// and a nontrivial stride selects the progression 1 (mod stride).
fn sieve(lo: u64, hi: u64, stride: u64, seeds: &[u64]) -> Vec<u64> {
    let first = lo + (stride + 1 - lo % stride) % stride;
    let n = (hi - first).div_ceil(stride) as usize;
    let mut keep = vec![true; n];
    for &q in seeds {
        if q * q >= hi {
            break;
        }
        if stride % q == 0 {
            continue;
        }
        let mut k = ((q - first % q) * power(stride, q - 2, q)) % q;
        if q * q > first + k * stride {
            k += (q * q - first - k * stride).div_ceil(q * stride) * q;
        }
        for j in (k as usize..n).step_by(q as usize) {
            keep[j] = false;
        }
    }
    keep.into_iter()
        .enumerate()
        .filter(|x| x.1)
        .map(|(j, _)| first + stride * j as u64)
        .filter(|&p| p > 2 && p != 11 && p != 29)
        .collect()
}

fn traces(ps: &[u64]) -> Vec<u8> {
    let mut input = tempfile::NamedTempFile::new().unwrap();
    let mut bytes = Vec::with_capacity(12 * ps.len());
    for p in ps {
        writeln!(bytes, "{p}").unwrap();
    }
    input.write_all(&bytes).unwrap();
    let output = if let Some(gp) = env::var_os("TRACE_PARI_GP") {
        Command::new(gp)
            .args(["-q", "-f", "-s", "64M", "pointcounts.gp"])
            .env("TRACE_PRIMES", input.path())
            .output()
    } else {
        let provider = env::var_os("ERGODIS_TOOLS").unwrap_or_else(|| "ergodis-tools".into());
        Command::new(provider)
            .args([
                "symmetric-power-l",
                "ap",
                "--curve",
                "0,-1,0,-77,289",
                "--primes",
            ])
            .arg(input.path())
            .arg("--verify")
            .output()
    }
    .expect("launch trace provider");
    assert!(
        output.status.success(),
        "trace provider: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn coefficient(t: i64, m: u64, tr: &Table) -> i64 {
    let c = tr[t.rem_euclid(29) as usize][(m % 29) as usize];
    if c > 0 && (t * t - 4 * m as i64) % 841 == 0 {
        30 * c
    } else {
        c
    }
}

struct Window {
    hash: [u8; 32],
    row: [i64; 3],
    bins: Bins,
}

fn window<const AUDIT: bool>(
    lo: u64,
    width: u64,
    stride: u64,
    seeds: &[u64],
    tr: &Table,
) -> Window {
    let stride = if AUDIT {
        if lo >= Z {
            29
        } else {
            2
        }
    } else {
        stride
    };
    let ps = sieve(lo, lo + width, stride, seeds);
    let raw = traces(&ps);
    let mut lines = std::str::from_utf8(&raw).unwrap().lines();
    let mut bins = Bins::new();
    let mut row = [ps.len() as i64, 0, 0];
    for p in ps {
        let (q, a) = lines
            .next()
            .expect("missing trace")
            .split_once(' ')
            .expect("trace format");
        assert_eq!(q.parse::<u64>().unwrap(), p);
        let a = a.parse::<i64>().unwrap();
        assert!(a.unsigned_abs() <= (4 * p).isqrt());
        if lo >= Y {
            if AUDIT {
                let c = tr[a.rem_euclid(29) as usize][(p % 29) as usize];
                if c > 0 {
                    row[1] += if (p as i64 - 631 * a * a) % 841 == 0 {
                        30 * c
                    } else {
                        c
                    };
                } else {
                    row[2] += c;
                }
            } else {
                let c = coefficient(a, p, tr);
                row[1 + (c < 0) as usize] += c;
            }
            continue;
        }
        let (mut u, mut v, mut m, mut j) = (2, a, p, 1);
        while m < Y {
            let c = coefficient(v, m, tr);
            if c != 0 {
                let w = 1u64 << m.ilog2().saturating_sub(8);
                *bins.entry((m / w * w, w, j, c > 0)).or_default() += c;
            }
            (u, v, m, j) = (v, a * v - p as i64 * u, m * p, j + 1);
        }
    }
    assert_eq!(lines.next(), None, "extra trace");
    Window {
        hash: Sha256::digest(raw).into(),
        row,
        bins,
    }
}

fn render(lo: u64, windows: Vec<Window>) -> String {
    let mut digest = Sha256::new();
    for window in &windows {
        digest.update(window.hash);
    }
    let hash = format!("{:x}", digest.finalize());
    let mut out = String::new();
    if lo == 0 {
        assert_eq!(hash, LOW_HASH);
        let mut bins = Bins::new();
        for window in windows {
            for (k, c) in window.bins {
                *bins.entry(k).or_default() += c;
            }
        }
        // Preserve the input convention. The enclosing sum corrects
        // the separate 11² term before evaluation.
        for j in 1..=7 {
            bins.insert((11u64.pow(j), 1, j, true), if j == 1 { 2 } else { 24 });
        }
        for ((m, w, j, _), c) in bins {
            out.push_str(&format!("{m} {w} {j} {c}\n"));
        }
        assert_eq!(format!("{:x}", Sha256::digest(&out)), BIN_HASH);
    } else {
        out.push_str(&format!("{{\"digest\":\"{hash}\",\"rows\":["));
        for (i, window) in windows.iter().enumerate() {
            let [count, plus, minus] = window.row;
            if i != 0 {
                out.push(',');
            }
            out.push_str(&format!("[{count},{plus},{minus}]"));
        }
        out.push_str("]}\n");
    }
    out
}

fn run<const AUDIT: bool>(target: &str, generate: bool) {
    let jobs = [
        ("bins", 0, Y, 1 << 20, 1),
        ("direct_all.json", Y, Z, 1 << 21, 1),
        ("direct_one.json", Z, END, 1 << 26, 58),
    ];
    assert!(target == "all" || jobs.iter().any(|j| j.0 == target));
    let tr = if AUDIT { audit_table() } else { table() };
    let ps = seeds();
    for (name, lo, hi, width, stride) in jobs {
        if target != "all" && target != name {
            continue;
        }
        let windows = (0..(hi - lo) / width)
            .into_par_iter()
            .map(|i| window::<AUDIT>(lo + i * width, width, stride, &ps, &tr))
            .collect();
        let contents = render(lo, windows);
        if !generate {
            assert!(
                fs::read(name).unwrap() == contents.as_bytes(),
                "{name} mismatch"
            );
        } else {
            fs::write(name, &contents).unwrap();
        }
        println!("{name} {} {:x}", contents.len(), Sha256::digest(&contents));
    }
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    assert!(
        args.len() == 2 && matches!(args[0].as_str(), "check" | "generate" | "audit"),
        "usage: traces check|generate|audit all|bins|direct_all.json|direct_one.json"
    );
    if args[0] == "audit" {
        run::<true>(&args[1], false);
    } else {
        run::<false>(&args[1], args[0] == "generate");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn character_sums() {
        assert_eq!(table(), audit_table());
    }

    #[test]
    fn prime_ranges() {
        let seeds = seeds();
        for lo in [0, Y - 201, Z + 401, END - 5000] {
            let hi = lo + 4096;
            let ps = sieve(lo, hi, 1, &seeds);
            assert_eq!(ps, sieve(lo, hi, 2, &seeds));
            let ones: Vec<u64> = ps.into_iter().filter(|p| p % 29 == 1).collect();
            assert_eq!(ones, sieve(lo, hi, 29, &seeds));
            assert_eq!(ones, sieve(lo, hi, 58, &seeds));
        }
    }

    #[test]
    fn certificates() {
        for (file, expected) in [
            ("bins", BIN_HASH),
            (
                "direct_all.json",
                "de28fdf2fe9197060e8352da5307ac3a46d5d5944b451e3b2eca3b16a48079b1",
            ),
            (
                "direct_one.json",
                "641fbe094e29546aadeee8b222c98deb5dfcf6d093a79444c53df66dc8f78f92",
            ),
        ] {
            assert_eq!(
                format!("{:x}", Sha256::digest(fs::read(file).unwrap())),
                expected
            );
        }
    }

    #[test]
    #[ignore = "uses the configured point count provider"]
    fn first_windows() {
        let seeds = seeds();
        assert_eq!(traces(&[3, 5, 7, 13]), b"3 -1\n5 -3\n7 -2\n13 -4\n");
        for (low, width, stride, row) in [
            (Y, 1 << 21, 1, [116234, 85620, -83722]),
            (Z, 1 << 26, 58, [107912, 138764, -91088]),
        ] {
            let w = window::<false>(low, width, stride, &seeds, &table());
            let v = window::<true>(low, width, stride, &seeds, &audit_table());
            assert_eq!(w.row, row);
            assert_eq!(v.row, row);
            assert_eq!(w.hash, v.hash);
        }
    }
}
