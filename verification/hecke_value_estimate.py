"""Check the relative unit index, smoothed prime sums and rational isolation scale."""

import json
from collections import Counter
from functools import cache

from sage.all import (EllipticCurve, Matrix, PolynomialRing, QQ, RealBallField, ZZ, pari,
                      prime_range, set_random_seed)

from selmer_descent_rows import HERE, Marking

BALLS = RealBallField(128)
CUTOFFS = (10000, 100000, 1000000, 9000000)


def local_fields(marked):
    octic = marked.octic
    quadratic = octic.extension(PolynomialRing(octic, "v").gen()**2-marked.d, "w")
    cubic = marked.tower.base_field()
    polynomials = [octic.defining_polynomial(), quadratic.absolute_field("v2").defining_polynomial(),
                   cubic.absolute_field("v3").defining_polynomial(), marked.field.defining_polynomial()]
    return [pari.nfinit(pari(poly)) for poly in polynomials]


def unit_index(marked, nf):
    overgroup = json.loads((HERE / "hecke_unit_overgroup.json").read_text())
    first = json.loads((HERE / "selmer_unit_coordinates.json").read_text())
    basis = [pari.Col(list(map(ZZ, row))) for row in overgroup["units"]]
    old = [pari.Col(list(map(ZZ, row))) for row in first]
    matrix = Matrix(ZZ, overgroup["old_generators"])
    roots = [pari(x.polynomial()) for x in marked.conjugates]

    def image(unit, power):
        return nf.nfalgtobasis(nf.nfgaloisapply(roots[power], unit))

    for unit in basis:
        assert len(unit) == 48 and nf.nfeltnorm(unit) == 1
        assert nf.nfeltmul(unit, image(unit, 3)) == 1
        assert nf.nfeltmul(unit, nf.nfeltmul(image(unit, 2), image(unit, 4))) == 1
    for i, row in enumerate(matrix):
        product = pari(1)
        for unit, exponent in zip(basis, row):
            product = nf.nfeltmul(product, nf.nfeltpow(unit, exponent))
        assert nf.nfalgtobasis(product) == image(old[i//2], i % 2)
    return abs(matrix.det())


@cache
def cycle_degrees(trace, determinant, scalar):
    # Embeddings are the orbits of nonzero vectors under scalar subgroups.
    a, b, c, d = ((4*trace % 7, 0, 0, 4*trace % 7) if scalar
                  else (0, -determinant, 1, trace))
    twist = determinant**2 % 7
    fields = []
    for order in (6, 3, 2, 1):
        scales = [pow(3, j*(6//order), 7) for j in range(order)]

        def representative(x, y):
            return min((s*x % 7, s*y % 7) for s in scales)

        points = {representative(x, y) for x in range(7) for y in range(7) if x or y}
        lengths = []
        while points:
            x, y = next(iter(points))
            length = 0
            while (x, y) in points:
                points.remove((x, y))
                x, y = representative(twist*(a*x+b*y), twist*(c*x+d*y))
                length += 1
            lengths.append(length)
        fields.append(tuple(sorted(lengths)))
    return tuple(fields)


@cache
def quotient_degrees(fields):
    counts = Counter()
    for degrees, sign in zip(fields, (1, -1, -1, 1)):
        for degree in degrees:
            counts[degree] += sign
    return tuple((degree, n) for degree, n in counts.items() if n)


def decomposition(fields, p):
    return tuple(tuple(sorted(int(q[3]) for q in nf.idealprimedec(p))) for nf in fields)


def residue_sums(fields, polynomial):
    elliptic = pari.ellinit([0, -1, 0, -77, 289])
    bad = {p: decomposition(fields, p) for p in (2, 7, 11)}
    index_primes = {int(p) for p, _ in polynomial.discriminant().factor()}
    octic = pari(polynomial)
    checks = set(map(int, prime_range(180))) | {65731}
    # Store nine times each real cutoff so all strict prime-power comparisons are exact.
    thresholds = sorted({j*x for x in CUTOFFS for j in (1, 9)})
    sums = {n: [BALLS(0), BALLS(0)] for n in thresholds}
    for p in map(int, prime_range(max(CUTOFFS))):
        if p in bad:
            shape = bad[p]
        else:
            trace = int(pari.ellap(elliptic, p)) % 7
            det = p % 7
            scalar = False
            if (trace**2-4*det) % 7 == 0:
                # Repeated eigenvalues admit scalar and nontrivial Jordan classes.
                if p in index_primes:
                    scalar = len(fields[0].idealprimedec(p, 1)) == 8
                else:
                    x = pari.Mod(octic.variable(), octic*pari.Mod(1, p))
                    scalar = x**p == x
            shape = cycle_degrees(trace, det, scalar)
            if p in checks:
                assert shape == decomposition(fields, p)
        for degree, count in quotient_degrees(shape):
            q = p**degree
            if q >= max(CUTOFFS):
                continue
            log_q = BALLS(q).log()
            power, m = q, 1
            while power < max(CUTOFFS):
                first = BALLS(count)/(m*power)
                second = count*log_q/BALLS(power).sqrt()
                for n in thresholds:
                    if 9*power < n:
                        sums[n][0] += first
                        sums[n][1] += second
                power *= q
                m += 1

    def weighted(n):
        x = BALLS(n)/9
        first, second = sums[n]
        return x.sqrt()*x.log()*first-second

    estimates = {}
    for cutoff in CUTOFFS:
        x = BALLS(cutoff)
        middle = 3*(weighted(9*cutoff)-weighted(cutoff))/(2*x.sqrt()*(3*x).log())
        # Belabas-Friedman (21), summed over the four fields in the zeta quotient.
        error = BALLS(0)
        for nf in fields:
            log_disc = BALLS(abs(ZZ(nf[2]))).log()
            degree = int(nf.nf_get_pol().poldegree())
            error += ((1+BALLS(9).log()/4+6/(x/9).log())*(log_disc.sqrt()+2)**2
                      + (degree-1)*3*BALLS(9).log()/x.sqrt())
        error *= 3/(2*x.sqrt()*(3*x).log())
        estimates[cutoff] = middle.exp(), (middle-error).exp(), (middle+error).exp()
    return bad, estimates


def scaled_bounds(lo, hi, scale):
    return [int((lo*scale).lower().floor()), int((hi*scale).upper().ceil())]


def certificate():
    set_random_seed(0)
    marked = Marking(EllipticCurve([0, -1, 0, -77, 289]))
    fields = local_fields(marked)
    index = unit_index(marked, fields[-1])
    assert index == 290709
    reg = json.loads((HERE / "selmer_relative_regulator.json").read_text())
    q0 = ZZ(reg["scaled_regulator_floor"])
    scale = ZZ(10)**reg["regulator_decimal_places"]
    prefactor = BALLS(ZZ(reg["absolute_conductor"]))*scale/(2*BALLS.pi())**8
    multiplier = index*reg["class_number_multiplier"]
    denominator = ZZ(reg["relative_unit_index_upper_bound"])//index
    bad, estimates = residue_sums(fields, marked.octic.defining_polynomial())
    records = []
    for x, (mid, lo, hi) in estimates.items():
        center = mid*prefactor/q0
        approx = scaled_bounds(center*multiplier*q0/(q0+1), center*multiplier, 10**9)
        records.append({"cutoff": x, "smoothed_L_squared_in_billionths": scaled_bounds(mid, mid, 10**9),
                        "smoothed_normalized_value_in_billionths": approx,
                        "conditional_normalized_interval_in_millionths":
                        scaled_bounds(lo*prefactor*multiplier/(q0+1), hi*prefactor*multiplier/q0, 10**6)})
    assert records[-1]["conditional_normalized_interval_in_millionths"][0] < 10**6
    assert records[-1]["conditional_normalized_interval_in_millionths"][1] > 10**6
    return {"unit_subgroup_index_gain": int(index), "candidate_Y_denominator": int(multiplier),
            "remaining_index_upper_bound": str(denominator),
            "sufficient_Y_radius_reciprocal": str(denominator*multiplier),
            "signatures_in_order_K_M2_M3_M": [[int(t) for t in nf[1]] for nf in fields],
            "bad_prime_residue_degrees": bad, "checked_good_prime_count": len(prime_range(180))-3+1,
            "estimate_series": records}


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
