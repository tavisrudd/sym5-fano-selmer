use crate::arith::*;
fn poch(x: Q, n: i64) -> Q {
    (0..n).fold(q(1), |v, i| v * (&x + i))
}
fn dim(j: i64, d: i64) -> Q {
    poch(q(d - 2), j) * (2 * j + d - 2) / poch(q(1), j) / (d - 2)
}
fn zonal(d: i64, n: i64) -> Vec<Q> {
    let mut ps = vec![q(1), Q::x()];
    for j in 1..n {
        ps.push(
            (Q::x() * &ps[j as usize] * (2 * j + d - 2) - &ps[j as usize - 1] * j) / (j + d - 2),
        );
    }
    ps.truncate(n as usize + 1);
    ps
}
fn coefficients(mut p: Q) -> Vec<Q> {
    let ps = zonal(181, p.deg());
    let mut v = vec![q(0); ps.len()];
    for (j, z) in ps.iter().enumerate().rev() {
        v[j] = p.coeff(j as i64) / z.coeff(j as i64);
        p = p - z * &v[j];
    }
    assert_eq!(p.deg(), -1);
    v
}
struct Branch {
    j: usize,
    l: i64,
    p: Q,
    mult: Q,
}
fn branches(n: i64) -> Vec<Branch> {
    let mut out = vec![];
    for l in 0..=n {
        let c = dim(l, 180) * poch(q(181) / 2, l) / poch(q(90), l);
        for (m, p) in zonal(181 + 2 * l, n - l).into_iter().enumerate() {
            let j = m + l as usize;
            let mult = &c * dim(m as i64, 181 + 2 * l) / dim(j as i64, 181);
            out.push(Branch { j, l, p, mult });
        }
    }
    out
}
// The reversed polynomial at 1+x gives Bernstein coefficients
// in reverse order, scaled by positive binomial coefficients.
fn rational_sign(p: &Q, depth: usize) -> usize {
    let mut rev = q(0);
    for k in 0..=p.deg() {
        rev = rev * Q::x() + p.coeff(k);
    }
    let test = rev.at(&(Q::x() + 1));
    assert!(p.coeff(0).ball().positive() && test.coeff(0).ball().positive());
    if (0..=test.deg()).all(|i| {
        let c = test.coeff(i);
        c.deg() < 0 || c.ball().positive()
    }) {
        return 1;
    }
    assert!(depth > 0);
    rational_sign(&p.at(&(Q::x() / 2)), depth - 1)
        + rational_sign(&p.at(&((Q::x() + 1) / 2)), depth - 1)
}
fn tail(co: &[Q], e: i64) -> [usize; 2] {
    let n = co.len() as i64 - 1;
    let nu = q(92) + q(e) / 2;
    let mut b = vec![[q(1), q(0)], [q(0), q(1)]];
    for i in 1..n as usize {
        b.push(std::array::from_fn(|t| {
            (&nu + i as i64) * Q::x() * &b[i][t] - &b[i - 1][t]
        }));
    }
    let (mut h, mut k, mut m) = (q(0), q(0), q(0));
    for Branch { j, l, p, mult } in branches(n) {
        if (j as i64 - l) % 2 != e {
            continue;
        }
        let v: [Q; 2] = std::array::from_fn(|t| {
            (e..=p.deg())
                .step_by(2)
                .map(|i| {
                    p.coeff(i)
                        * poch(q(3) + q(e) / 2, i / 2)
                        * Q::x().pow(i / 2)
                        * &b[(l + i / 2) as usize][t]
                })
                .sum()
        });
        let a = &co[j] * mult;
        h = h + &a * v[0].pow(2);
        k = k + &a * &v[0] * &v[1];
        m = m + a * v[1].pow(2);
    }
    let det = &h * m - k.pow(2);
    [h, det].map(|p| rational_sign(&p.strip().at(&(Q::x() * 2 / 85)), 16))
}

const N: i64 = 440;
fn radial(l: i64, k: i64) -> A {
    let x = q(93) + q(k) / 2;
    let mut t = (poch(q(3), 90) / poch(&x - 90, 90) / poch(x, l)).ball();
    let mut out = a(0);
    for i in 0..=N {
        out.set(i, &t);
        t = t / (-2 * (i + 1) * (186 + 2 * l + k + 2 * i));
    }
    out
}
fn moments(f: &[Q], g: &[Q]) -> (A, A) {
    let mut cache = std::collections::HashMap::new();
    let (mut u, mut v) = (a(0), a(0));
    for Branch { j, l, p, mult } in branches(f.len() as i64 - 1) {
        let y = (0..=p.deg())
            .map(|k| {
                let c = p.coeff(k);
                if c.deg() < 0 {
                    return a(0);
                }
                c.ball() * &*cache.entry((l, k)).or_insert_with(|| radial(l, k))
            })
            .sum::<A>();
        let prod = (y.pow(2) * (A::x() / 4).pow(l)).trunc(N + 1) * mult.ball();
        u = u + &prod * f[j].ball();
        if j < g.len() {
            v = v + prod * g[j].ball()
        }
    }
    (u, v)
}
fn positive(p: &A, depth: usize) {
    let mut rev = a(0);
    for i in 0..=p.deg() {
        rev.set(p.deg() - i, &p.coeff(i));
    }
    let test = rev.at(&(A::x() + 1));
    if (0..=p.deg()).all(|i| test.coeff(i).positive()) {
        return;
    }
    assert!(depth > 0 && p.coeff(0).positive() && test.coeff(0).positive());
    positive(&p.at(&(A::x() / 2)), depth - 1);
    positive(&p.at(&((A::x() + 1) / 2)), depth - 1);
}
fn transforms() -> (A, A, A, A) {
    let weights = [
        1000,
        70986,
        2461539,
        55079645,
        901222244,
        11224940168,
        113900728830,
        907635979408,
        6241951637502,
        32737626809162,
        140825384035166,
        521701365178884,
    ];
    let z = zonal(181, 11)
        .into_iter()
        .zip(weights)
        .map(|(p, c)| p * c)
        .sum::<Q>();
    let p = [175043, 2591, -109455, 8095, 23727]
        .iter()
        .rev()
        .fold(q(0), |u, &b| u * Q::x() + b);
    let g = z.pow(2) * p;
    let f = &g * (Q::x() - q(486) / 1000);
    let at_one = f.at(&q(1)).ball();
    let (ff, gg) = (coefficients(f), coefficients(g));
    assert_eq!(tail(&ff, 0), [24, 2]);
    assert_eq!(tail(&ff, 1), [28, 5]);
    assert_eq!(tail(&gg, 0), [17, 2]);
    assert_eq!(tail(&gg, 1), [17, 2]);
    println!("Exact rational Bessel signs verified");
    let (f, g) = moments(&ff, &gg);
    let tol = dec("1e-45") * g.coeff(0);
    assert!(tol.positive());
    let m = N + 1;
    for d in 0..=2 {
        let rem = g.coeff(0) * 4 * a(m).pow(d) * a(12100).pow(m - d)
            / (poch(q(1), m) * poch(q(90), m)).ball();
        assert!(rem.lt(&tol) && 8 * 12100 < (m + 1) * (90 + m));
    }
    positive(&(g.der().der() - &tol).at(&(A::x() * 12100)), 12);
    assert!((g.der().at(&a(12100)) + &tol).lt(&a(0)));
    assert!(g.at(&a(7225)).gt(&tol));
    positive(
        &(&f + dec("0.5954") * g.at(&(A::x() + dec("561.91"))) - &tol * 2).at(&(A::x() * 7225)),
        12,
    );
    println!("Degree-440 interval and remainder signs verified");
    (f, g, tol, at_one)
}

fn pow(x: i64, k: i64) -> i64 {
    (0..k).fold(1, |z, _| z * (x % 29) % 29)
}
// Count the small reductions by direct enumeration independently of
// the elliptic curve library used for the large trace tables.
fn local_costs() {
    let mut allowed = vec![];
    for p in 3_i64..1433 {
        if p == 29 || (2..).take_while(|i| i * i <= p).any(|i| p % i == 0) {
            continue;
        }
        let mut counts = vec![0_i64; p as usize];
        for y in 0..p {
            counts[(y * y % p) as usize] += 1;
        }
        let tr = p
            - (0..p)
                .map(|x| counts[(x * x * x - x * x - 77 * x + 289).rem_euclid(p) as usize])
                .sum::<i64>();
        let t = (tr * pow(p, 5)).rem_euclid(29);
        let det = pow(p, 11);
        if [7, 13, 83, 181].contains(&p) {
            let roots: Vec<_> = (1..29)
                .filter(|i| (i * i - t * i + det) % 29 == 0)
                .collect();
            assert_eq!(roots.len(), 2);
            assert!(roots.contains(&if p == 7 { 12 } else { 1 }));
        }
        let (mut n, mut u, mut v) = (p, 2, t);
        while n < 1433 {
            let ok = if p == 11 {
                [10, 12].iter().any(|&k| pow(n, k) == 1)
            } else {
                (v * v - (1 + pow(n, 11)).pow(2)) % 29 == 0
            };
            if ok {
                allowed.push(n);
            }
            n *= p;
            (u, v) = (v, (t * v - det * u).rem_euclid(29));
        }
    }
    allowed.sort();
    assert_eq!(
        allowed,
        [13, 49, 83, 169, 181, 317, 359, 883, 1117, 1181, 1291]
    );
    let levels = [
        0, 57531, 12056, 69588, 3014, 60545, 15071, 72602, 6028, 63559, 13828, 58774, 9042, 66574,
    ];
    let cost = |x| match x {
        13 => 2263,
        83 => 3213,
        181 => 4294,
        49 => 2509,
        _ => 0,
    };
    assert!(a(1433).log().gt(&(a(72602) / 10000)));
    for n in allowed {
        let k = (0..14)
            .position(|i| [1, 28].contains(&((pow(2, 28 - i) * n) % 29)))
            .unwrap();
        let jump = (0..14)
            .map(|i| levels[(i + k) % 14] - levels[i])
            .max()
            .unwrap();
        assert!(a(n).log().gt(&(a(jump) / 10000 + a(cost(n)) / 1000)));
    }
    let mut bonus = a(levels[7]) / 10000 + a(29).log() / 29;
    let mut penalty = a(29).log() * 28 / 29;
    for (n, count, size) in [
        (13, 14, 12),
        (13, 14, 156),
        (83, 14, 82),
        (181, 14, 180),
        (49, 7, 50),
    ] {
        let t = a(count * cost(n)) / 1000;
        bonus = bonus + &t / size;
        penalty = penalty + t * (size - 1) / size;
    }
    assert!(bonus.gt(&dec("11.4533")) && penalty.lt(&dec("185.2")));
}

fn real_check() -> Vec<(A, A)> {
    let rows: Vec<[i64; 2]> = serde_json::from_str(include_str!("../real_weights.json")).unwrap();
    let weights: Vec<_> = rows
        .into_iter()
        .map(|[i, c]| {
            assert!((1..=580).contains(&i) && c > 0);
            (a(i) / 10, a(c) / 1_000_000)
        })
        .collect();
    let total = weights.iter().map(|(_, c)| c.clone()).sum::<A>();
    let curve = weights.iter().map(|(f, c)| c * f.pow(2)).sum::<A>();
    assert!(total.lt(&dec("2.05")) && curve.lt(&a(459)));
    let (r, w, b) = (dec("0.998"), dec("0.37"), dec("0.6"));
    for (n, start, end) in [(20000, 0, 1000), (1000, 50, 5000)] {
        let z = r.pow(2) * (a(-4 * start) / n).exp();
        let second = &b * 2 + &w * 32 * &z / (a(1) - z).pow(2) + &curve;
        let error = second / (8 * n * n);
        for i in start..=end {
            let u = a(i) / n;
            let z = r.pow(2) * (&u * (-4)).exp();
            let gap = &b * u.pow(2) - &w * 4 * &u - &w * 2 * (a(1) - z).log() + dec("0.419");
            let value = weights.iter().map(|(f, c)| c * (f * &u).cos()).sum::<A>();
            assert!((gap - value).gt(&error), "real grid: {i}/{n}");
        }
    }
    assert!((&b * 25 - &w * 20).gt(&total) && (&b * 10).gt(&(&w * 4)));
    weights
}

pub fn check() {
    local_costs();
    let weights = real_check();
    let (f, g, tol, at_one) = transforms();
    let pi = A::pi();
    let w = dec("0.546");
    let lam = &w / dec("0.37");
    let h = a(2).log() * 560 + a(29).log() * 9 + dec("11.4533") * 2;
    let z = (w.pow(2) * 8 / 3 + dec("0.0009")) * 784;
    let real =
        &w * (-4) * (a(100) / 99).log() - &lam * dec("0.419") - &w * 4 * (a(1000) / 999).log();
    let diag = &w * 4 * a(50).log() + &lam * dec("2.05") + &w * 4 * dec("0.998").atanh();
    let m = (&w * 4 * h - &z + real * 28) * 4;
    let d = (z - &w * (784 * 4) * dec("0.06").log() + &w * 8 * dec("185.2") + diag * 28) * 4;
    assert!(m.gt(&a(1288)) && d.lt(&a(27142)));
    let k = &pi / (&w * 2);
    let beta = w.pow(2) * (4 * 784 * 16) / pi.pow(2) * (a(1) - k.pow(2) * dec("0.0009") / 2);
    let r2 = &m / dec("1.028");
    let c = &r2 * k.pow(2) * 6 / 112;
    let b = beta / (&r2 * 2);
    assert!(c.lt(&dec("555.55")) && b.gt(&dec("0.6025")));
    let mut lower = f.coeff(0) + b * (g.at(&c) - &tol);
    let gamma = &lam * dec("0.6");
    for (freq, weight) in weights.iter().take(4) {
        let ci = &r2 * freq.pow(2) * 6 / (&gamma * 56);
        assert!(ci.lt(&a(12100)));
        lower = lower + &lam * (4 * 28) * weight * (g.at(&ci) - &tol) / (&r2 * 2);
    }
    assert!(lower.positive());
    let conductor = a(2).pow(60) * a(11).pow(28) * a(29).pow(30);
    let y = (poch(q(1), 4) / poch(q(91), 4) / (poch(q(1), 2) / poch(q(91), 2)).pow(2)).ball();
    let factor =
        a(29).pow(3) * gamma.pow(6) * conductor.pow(6) * a(7).pow(15) / 64 / (&pi * 2).pow(180)
            * poch(q(1), 90).ball()
            / (pi * r2).pow(90)
            * y
            * at_one
            * (a(1) + d / m)
            / lower;
    for (log_l, cap, power) in [("18.57", "28.126", 177), ("1.477475", "21.772", 172)] {
        assert!((&factor * dec(log_l).exp()).lt(&(dec(cap) * a(29).pow(power))));
        println!("log L < {log_l}: 29^b H < {cap} * 29^{power}");
    }
}
