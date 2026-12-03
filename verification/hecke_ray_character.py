"""Recover the faithful octic character, its finite Gauss sum and a rigorous series cutoff.

The Euler-product tail uses Dusart's explicit bounds for pi(x) (arXiv:1002.0442v1,
Theorem 6.9, (6.6)); a sum over exact prime counts is computed only as a check."""

import json
from math import prod

import numpy as np
from sage.all import (CyclotomicField, EllipticCurve, PolynomialRing, QQ, RealBallField,
                      ZZ, factorial, pari, prime_pi, prime_range, set_random_seed)

from hecke_value_estimate import cycle_degrees
from selmer_descent_fields import marked_tower


def ray_character():
    curve = EllipticCurve([0, -1, 0, -77, 289])
    field, _, _, d, cubic, _ = marked_tower(curve)
    x, y = pari("x"), pari("y")
    base = pari.Polrev(field.defining_polynomial().list(), y)
    bnf = pari.bnfinit(base, 1)
    assert bnf.bnfcertify() == 1 and int(bnf.bnf_get_no()) == 1

    def integral_model(poly):
        den = ZZ.one()
        for c in poly:
            den = den.lcm(c.denominator())
        coeffs = [c * den**(poly.degree()-j) for j, c in enumerate(poly)]
        assert all(c.denominator() == 1 for c in coeffs)
        return pari.Polrev([pari.Mod(pari.Polrev(c.polynomial().list(), y), base)
                            for c in coeffs], x)

    variable = PolynomialRing(field, "v").gen()
    h2 = integral_model(variable**2-d)
    h3 = integral_model(cubic.relative_polynomial())
    f2 = bnf.rnfdisc(h2)[0]
    factors = bnf.idealfactor(bnf.rnfdisc(h3)[0])
    f3 = pari.idealhnf(bnf, 1)
    for prime, exponent in zip(factors[0], factors[1]):
        assert int(exponent) % 2 == 0
        f3 = bnf.idealmul(f3, bnf.idealpow(prime, exponent//2))
    conductor = bnf.idealintersect(f2, f3)
    signs = [int(v < 0) for v in bnf.nfeltsign(-h2.polcoef(0))]
    assert signs == [1, 0] and bnf.idealnorm(conductor) == 200704
    modulus = pari([conductor, signs])
    ray = bnf.bnrinit(modulus, 1)
    orders = ray[4][1]
    assert list(orders) == [6, 6, 2, 2]
    h_quad, h_cub = (pari.rnfnormgroup(ray, poly) for poly in (h2, h3))

    def trivial_power(char, power, subgroup):
        return all(sum(power*c*v/n for c, v, n in zip(char, col, orders)).denominator() == 1
                   for col in subgroup)

    chars = [c for c in pari.bnrchar(ray, 6*pari.matid(len(orders)))
             if pari.charorder(orders, c) == 6 and pari.bnrconductor(ray, c) == modulus
             and trivial_power(c, 3, h_quad) and trivial_power(c, 2, h_cub)]
    assert len(chars) == 2
    place = next(v for v in bnf.idealprimedec(11) if int(v[2]) == 7)
    char, = [c for c in chars if pari.chareval(ray, c, place) == pari(1)/3]
    return bnf, ray, char, conductor


def exact_phase(bnf, ray, char, conductor):
    # A positive generator at the sign-ramified place removes the ideal prefactor.
    df = bnf.idealmul(pari("nf->nf.diff")(bnf), conductor)
    c = bnf.bnfisprincipal(df, 3)[1]
    if bnf.nfeltsign(c)[0] < 0:
        c = -c
    assert bnf.idealhnf(c) == df and bnf.nfeltsign(c)[0] == 1
    exponent = int(conductor[0, 0])
    assert exponent == 28
    basis = pari.matid(8)
    additive = [bnf.nfelttrace(bnf.nfeltdiv(v, c))*exponent for v in basis]
    assert all(v.denominator() == 1 for v in additive)
    trace = np.array([int(v) % exponent for v in additive], dtype=np.int64)

    star = bnf.idealstar(conductor, 2)
    orders, generators = star[1][1], star[1][2]
    assert prod(map(int, orders)) == 82944
    # Each row represents one invertible residue in integral-basis coordinates mod 28.
    rows = np.eye(1, 8, dtype=np.int64)
    phases = np.zeros(1, dtype=np.int64)
    for gen, order in zip(generators, orders):
        unit = bnf.nfalgtobasis(gen)
        shift = 28
        while bnf.nfeltsign(unit)[0] < 0:
            unit += shift*basis[0]
            shift *= 2
        phase = int(6*pari.chareval(ray, char, unit))
        matrix = np.array([[int(v) % exponent for v in bnf.nfalgtobasis(bnf.nfeltmul(unit, col))]
                           for col in basis], dtype=np.int64)
        orbit = [rows]
        for _ in range(1, int(order)):
            orbit.append(orbit[-1] @ matrix % exponent)
        rows = np.concatenate(orbit)
        phases = np.concatenate([(phases+j*phase) % 6 for j in range(int(order))])
    # The term i^(-1) is zeta_84^(-21), and sqrt(Nf) = 448.
    counts = np.bincount((3*(rows @ trace)+14*phases-21) % 84, minlength=84)
    field = CyclotomicField(84)
    root = field.gen()
    value = sum(int(count)*root**j for j, count in enumerate(counts))/448
    assert value * value.conjugate() == 1
    phase = pari.bnrrootnumber(ray, char, 1)
    assert abs(complex(value)-complex(phase)) < 1e-12
    coefficients = (7*value).polynomial().list()
    assert all(c.denominator() == 1 for c in coefficients)
    return list(map(int, coefficients))


def orbit_factor(trace, det, scalar, ring, root):
    a, b, c, d = (4*trace % 7, 0, 0, 4*trace % 7) if scalar else (0, -det, 1, trace)
    lines = {(1, v) for v in range(7)} | {(0, 1)}
    logs = {pow(3, k, 7): k for k in range(6)}
    product = ring.one()
    while lines:
        start = min(lines)
        point = start
        multiplier, length = 1, 0
        while point in lines:
            lines.remove(point)
            x, y = point
            u, v = det**2*(a*x+b*y) % 7, det**2*(c*x+d*y) % 7
            scale = u or v
            point = (1, v*pow(u, -1, 7) % 7) if u else (0, 1)
            multiplier = multiplier * scale % 7
            length += 1
        assert point == start
        product *= 1-root**logs[multiplier]*ring.gen()**length
    return product


def local_checks(bnf, ray, char, conductor):
    field = CyclotomicField(6)
    ring = PolynomialRing(field, "T")
    root, T = field.gen(), ring.gen()
    table = {}
    for det in range(1, 7):
        for tr in range(7):
            repeated = (tr*tr-4*det) % 7 == 0
            for scalar in ([False, True] if repeated else [False]):
                factor = orbit_factor(tr, det, scalar, ring, root)
                k, m2, m3, m = cycle_degrees(tr, det, scalar)
                conjugate = ring([c.conjugate() for c in factor])
                assert factor*conjugate*prod(1-T**f for f in m2+m3) == prod(1-T**f for f in k+m)
                table[tr, det, scalar] = factor

    elliptic = pari.ellinit([0, -1, 0, -77, 289])
    primes = list(map(int, prime_range(200))) + [65731]
    for p in primes:
        places = bnf.idealprimedec(p)
        actual = ring.one()
        for v in places:
            if p in (2, 7):
                # The conductor contains both places over each rational prime.
                assert bnf.idealval(conductor, v) > 0
                continue
            phase = 6*pari.chareval(ray, char, v)
            assert phase.denominator() == 1
            actual *= 1-root**int(phase)*T**int(v[3])
        if p in (2, 7):
            expected = ring.one()
        elif p == 11:
            expected = (1-T)*(1-root**2*T)
        else:
            tr, det = int(pari.ellap(elliptic, p)) % 7, p % 7
            scalar = (tr*tr-4*det) % 7 == 0 and len(places) == 8
            expected = table[tr, det, scalar]
        assert actual == expected, p
    return len(table), len(primes)


def prime_tail(bnf, conductor, c):
    balls = RealBallField(160)
    A = abs(ZZ(pari("nf->nf.disc")(bnf)))*ZZ(bnf.idealnorm(conductor))
    assert A == 2**16 * 7**9 * 11**6
    D = balls(A).sqrt()/(2*balls.pi())**4
    s = 7
    den = range(s, s+c)
    num = range(c+1-s, s)
    # Integrate the rational absolute gamma weight on the vertical line.
    residues = [QQ(prod(k*k-j*j for k in num)) /
                (2*j*prod(k*k-j*j for k in den if k != j)) for j in den]
    moment = (factorial(c-1)*factorial(c))**2*sum(residues)
    assert moment > 0
    z = PolynomialRing(QQ, "z").gen()
    # An independent polynomial identity checks every partial-fraction coefficient.
    assert sum(2*j*r*prod(z+k*k for k in den if k != j) for j, r in zip(den, residues)) == prod(z+k*k for k in num)
    B = 400000000
    # Certified tail: Dusart, arXiv:1002.0442v1, Theorem 6.9 (6.6):
    # x/(ln x - 1) <= pi(x) for x >= 5393 and pi(x) <= x/(ln x - 1.1) for x >= 60184.
    # Stieltjes integration by parts gives
    # sum_{p>B} p^-s = -pi(B) B^-s + s int_B^oo pi(t) t^(-s-1) dt
    #               <= (s/((s-1)(ln B - 1.1)) - 1/(ln B - 1)) B^(1-s).
    logB = balls(B).log()
    total = (QQ(s)/(s-1)/(logB-QQ(11)/10) - 1/(logB-1))*balls(B)**(1-s)
    # Check only: exact prime counts on a grid give a sharper sum.
    step = B//64
    low, count = B, int(prime_pi(B))
    at_cutoff = count
    counted = balls(0)
    while low < 4*B:
        high = low + step
        new_count = int(prime_pi(high))
        counted += (new_count-count)/balls(low)**s
        low, count = high, new_count
    counted += balls(low)**(1-s)/(s-1)
    assert counted.upper() < total.lower()
    bound = (D**(s-1)*moment*(QQ(1)/(s-1)+QQ(1)/s)
             * 8*balls(s).zeta()**8*total)
    assert bound < balls(2)/10**8
    return {"absolute_conductor": int(A), "cutoff_prime_inclusive": B,
            "number_of_rational_primes": at_cutoff, "contour": s, "gamma_parameter": c,
            "absolute_weight_integral": str(moment),
            "prime_tail_sum_upper_in_units_1e_minus_58": int((total*10**58).upper().ceil()),
            "prime_tail_sum_by_prime_counts_upper_in_units_1e_minus_58":
                int((counted*10**58).upper().ceil()),
            "L_error_upper_in_trillionths": int((bound*10**12).upper().ceil())}


def certificate():
    set_random_seed(0)
    pari.allocatemem(200000000, silent=True)
    bnf, ray, char, conductor = ray_character()
    phase = exact_phase(bnf, ray, char, conductor)
    classes, primes = local_checks(bnf, ray, char, conductor)
    return {"finite_conductor_norm": 200704, "infinite_conductor": [1, 0],
            "ray_group_invariants": [6, 6, 2, 2], "gauss_sum_terms": 82944,
            "root_number_times_7_in_zeta84_ascending": phase,
            "frobenius_classes_checked": classes, "rational_primes_checked": primes,
            "finite_euler_product_errors": [prime_tail(bnf, conductor, c) for c in (10, 11)]}


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
