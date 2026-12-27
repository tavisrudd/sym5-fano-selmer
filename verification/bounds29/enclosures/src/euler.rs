use crate::arith::*;
const Y: i64 = 1 << 26;
const Z: i64 = 1 << 32;
const Z1: i64 = 1 << 35;
const X: i64 = 1 << 53;

fn j(t: &A) -> A {
    (a(1) - t) * (((t + 1) / 2).dig() - (t / 2).dig()) / 2 + dec("0.5")
}
fn weight(n: &A, r: &A) -> A {
    let u = n.log() / r;
    let v = a(2) - &u;
    (j(&u) - j(&v) + (a(1) / (n * &u) - n / (a(X).pow(2) * v)) * (a(1) - a(2) / X).hull(&a(1)))
        / (r * (n + 1))
}
fn compact(n: i64) -> A {
    let x = a(n).log();
    a(1) / n - &x / (a(Y) * (a(Y).log() * 2 - &x))
}
fn extra(table: &str, lo: i64, hi: i64, width: i64, count: i64, r: &A) -> A {
    let v: serde_json::Value = serde_json::from_str(table).unwrap();
    let rows: Vec<[i64; 3]> = serde_json::from_value(v["rows"].clone()).unwrap();
    assert_eq!(rows.len() as i64 * width, hi - lo);
    let mut n = 0;
    let mut sum = a(0);
    for (i, [k, plus, minus]) in rows.into_iter().enumerate() {
        assert!(
            k > 0 && k <= width && (0..=360 * k).contains(&plus) && (-360 * k..=0).contains(&minus)
        );
        n += k;
        let l = a(lo + i as i64 * width);
        let h = &l + width - 1;
        sum = sum + weight(&l, r) * h.log() * plus + weight(&h, r) * l.log() * minus;
    }
    assert_eq!(n, count);
    sum
}
fn tail(k: i64, c: i64) -> A {
    let z = 1_i64 << k;
    let d = a(z).log();
    let r = a(1) / (&d * 840);
    assert!((a(4) / z).lt(&r.pow(2)));
    let u = (a(53 - k) / 53).pow(2);
    let bound = &u * a(2).log()
        + (a(1) - a(1) / 8 + a(1) / 27) * u.pow(2) / 2
        + u.pow(3) / (a(3) * (a(1) - &u));
    assert!(weight(&a(z), &a(X).log()).lt(&(a(1) / (&d * z))));
    ((a(1) / 28 + &r) * (bound + a(1) / (&d * z)) + r * 2 / d) * c
}
fn check_residues() {
    let mut table = [[0_i64; 29]; 29];
    fn pow(x: usize, k: usize) -> usize {
        (0..k).fold(1, |u, _| u * x % 29)
    }
    for u in 1..29 {
        for v in 1..29 {
            let z = pow(u, 26) * pow(v, 3) % 29;
            table[u * v % 29][(u + v) % 29] += match (z, pow(z, 7)) {
                (1, _) => 12,
                (28, _) => -12,
                (_, 1) => -2,
                (_, 28) => 2,
                _ => 0,
            };
        }
    }
    let mut bounds = Vec::new();
    for (d, row) in table.iter().enumerate().skip(1) {
        let m = row
            .iter()
            .enumerate()
            .map(|(t, &v)| {
                if (t * t + 116 - 4 * d) % 29 == 0 && v > 0 {
                    v * 30
                } else {
                    v
                }
            })
            .max()
            .unwrap();
        assert_eq!(
            m,
            match (d, pow(d, 7), pow(d, 14)) {
                (1, _, _) => 360,
                (28, _, _) => 0,
                (_, 1, _) => 60,
                (_, _, 1) => 14,
                _ => 12,
            }
        );
        bounds.push(m);
    }
    assert_eq!(bounds.iter().sum::<i64>(), 972);
}
pub fn check() {
    check_residues();
    let r = a(X).log();
    let pi = A::pi();
    let gamma = (a(2).log() * 60 + a(11).log() * 28 + a(29).log() * 30) * 6 - (&pi * 2).log() * 180;
    let completion = (gamma - (A::euler() + a(2).log()) * 180) / 53
        + pi.pow(4) * 180 / 48 / r.pow(2)
        - (dec("1.8") / r.pow(3) - a(6) / r.pow(4)) * 360
        - (pi.pow(2) / 12 - a(2).log()) * 180 / r.pow(2) * dec("2.45")
        + (a(1200) / &r + a(300) / r.pow(2)) / X;
    assert!(completion.lt(&dec("13.406")));
    assert!((pi.pow(2) / 4 - (&r + 1) * 2 / (X - 1)).gt(&dec("2.45")));
    let mut pos = a(0);
    let mut neg = a(0);
    let mut old = a(0);
    let mut removed = 0;
    for line in include_str!("../../traces/bins").lines() {
        let [m, w, k, c]: [i64; 4] = line
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        assert!(m >= 2 && w >= 1 && m + w <= Y && k >= 1);
        let h = m + w - 1;
        if c > 0 {
            pos = pos + compact(m) * c / k;
        } else {
            neg = neg + compact(h) * c / k;
        }
        if m == 121 {
            assert_eq!((w, k, c), (1, 2, 24));
            removed += 1;
            continue;
        }
        let (left, right) = if c > 0 { (m, h) } else { (h, m) };
        old = old + weight(&a(left), &r) * a(right).log() * c / k;
    }
    assert_eq!(removed, 1);
    assert!(old.lt(&dec("1.330")));
    let l = a(Y).log();
    let short =
        pos + neg / (a(1) + a(1) / 8192).pow(2) + (a(928) / &l + a(300) / l.pow(2)) * 2 / 8192;
    assert!(short.lt(&dec("1.576645")) && (compact(121) * 12).gt(&dec("0.09917")));
    assert!((short - compact(121) * 12).lt(&dec("1.477475")));
    let new = extra(
        include_str!("../../traces/direct_all.json"),
        Y,
        Z,
        1 << 21,
        199322412,
        &r,
    ) + extra(
        include_str!("../../traces/direct_one.json"),
        Z,
        Z1,
        1 << 26,
        45604485,
        &r,
    );
    assert!(new.lt(&dec("0.020")));
    let omit = tail(32, 612) + tail(35, 360);
    assert!(omit.lt(&dec("3.782")));
    let powers = (2..35)
        .map(|k| a(360) / k * (a(1) + (&l / k).exp() / (k - 1)) / Y)
        .sum::<A>()
        + a(264) / 10 / Z;
    assert!(powers.lt(&dec("0.024")));
    assert!((completion + old + new + omit + powers).lt(&dec("18.57")));
    println!("Faithful product: log < 18.57 directly, < 1.477475 on the critical line");
}
