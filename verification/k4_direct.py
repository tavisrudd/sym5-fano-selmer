"""K4: direct intersections on the Fano surface for the symmetric-fifth graph functional.

Member s=2 (t=6) of the marked icosahedral pencil, good prime p=61, coefficients mod ell=13.
The elliptic factor B: y^2 = x^3 + a4 x has j = 1728, so End(B) contains the automorphism
i(x, y) = (-x, iota y), and the Frobenius endomorphism is F = 5 + 6 i.

Moving the projector P onto the test correspondence turns the graph functional into
(2/120) sum_sigma sgn(sigma) alb f_e,*(f^*D_F^{ab} . f^*D_F^{cd}) with the normalized
divisor D_F = Gamma_F - B x 0 - p (0 x B), and D_F = 5 D_1 + 6 D_i in Pic(B x B).

This script
  * runs the existing fixed-line / arithmetic-diagonal method (original code) on this
    member and prime, which predicts the value of the functional;
  * solves exactly, without cohomology, the zero-cycles f^*A . f^*B on S for fibres
    A = (f_i - f_j)^*[T] and graphs A = Gamma_{+-i}^{ab}, re-verifies every closed point
    with the original incidence evaluator, checks it is a simple point, pushes it to each
    factor, and compares the number of points with the intersection number given by the
    fourfold pairing 4 I_0 (degree_check.py);
  * checks the theorem-of-the-cube step D_i + D_{-i} = 0 on fibres;
  * records the data of the graph-graph cycles Gamma_i . Gamma_i that were not solved
    (rational lines on which four star maps vanish); see the report.

Zero-cycles: msolve reduced Groebner basis, then linear algebra on the quotient algebra.

Usage:  sage -python k4_direct.py [--work DIR]   (prints the JSON certificate)
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

from sage.all import (EllipticCurve, GF, PolynomialRing, matrix, vector)

HERE = Path(__file__).resolve().parent
NOTES = HERE
sys.path.insert(0, str(NOTES))
import twist_fixed_lines as T  # noqa: E402  (also puts original on the path)
import fixed_lines  # noqa: E402
import detector_rows  # noqa: E402
from conjugate_pair import coefficients  # noqa: E402

P, S0, DIV, ELL = 61, 2, 12, 13
K = GF(P)


# ---------------------------------------------------------------- the marked cubic
def setup():
    s = K(S0)
    t = 6 / (s - 1)
    fixed_lines.PRIME = P
    _, basis = T.descended_basis(tuple(range(6)), P)
    chart = T.quotient_chart(s, DIV)
    markings = {}
    for h in fixed_lines.GROUP:
        i, j = h[4:]
        if i < j:
            forms = matrix(K, [T.edge_forms([row[q] for q in h], t) for row in basis])
            markings.setdefault((i, j), []).insert(0, forms)  # original uses the last h first
    pencil = run_path(str(NOTES / "elliptic-factor.py"))
    original, triples = pencil["cubic_identity"]()
    pencil["check_smooth"](original, K, t)
    a4, a6 = coefficients(s * s)[0]
    curve = EllipticCurve(K, [a4 / DIV**4, a6 / DIV**6])
    return t, basis, chart, markings, triples, curve


T6, BASIS, CHART, MARKING_SETS, TRIPLES, CURVE = setup()
MARKINGS = {ij: forms[0] for ij, forms in MARKING_SETS.items()}  # as in the original evaluator
PASSES = 6


def chart_data(pass_):
    """Marking choice per edge and permutation of the line chart for one solving pass."""
    marks = {ij: forms[pass_ % len(forms)] for ij, forms in MARKING_SETS.items()}
    perm = matrix(K, 5, 5, lambda i, j: int(j == (i + pass_) % 5))
    return marks, perm


ORDER = int(CURVE.cardinality())
assert CURVE.a6() == 0 and ORDER % ELL == 0 and ORDER % ELL**2 and (P - 1) % ELL
GEN = min((Q for Q in CURVE.points() if Q.order() == ELL), key=lambda Q: tuple(map(int, Q.xy())))
COFACTOR = ORDER // ELL
LOG = {}
for _Q in CURVE.points():
    _R = (pow(COFACTOR, -1, ELL) * COFACTOR) * _Q  # projection to the ell-primary part
    LOG[tuple(map(int, _Q))] = next(n for n in range(ELL) if n * GEN == _R)
TRACE = int(CURVE.trace_of_frobenius())
STAB = [g for g in fixed_lines.GROUP if g[5] == 5]
assert len(STAB) == 10
POINTS = None  # set after the automorphisms are known; [O] ~ 2[T] - [2T]


def frobenius_in_units():
    """iota with i(x, y) = (-x, iota y) and F = 5 + 6 i, checked on points over F_{p^4}."""
    roots = sorted(int(c) for c in K if c * c == -1)
    F4 = GF(P**4, "u")
    B4 = CURVE.change_ring(F4)
    sample = [B4.random_element() for _ in range(40)]
    for iota in roots:
        if all(B4([c**P for c in Q.xy()]) == 5 * Q + 6 * B4(-Q[0], iota * Q[1])
               for Q in sample if not Q.is_zero()):
            return iota
    raise AssertionError("F is not 5 + 6 i")


IOTA = frobenius_in_units()
AUT = {"i": (-1, IOTA), "-i": (-1, -IOTA)}  # (x, y) -> (alpha x, beta y)


def special_values():
    """Star values f_k and f_d - phi(f_c) on rational lines where two star maps vanish.
    Such lines lie on every untranslated graph; the fibre point T avoids these values so
    that no zero-cycle below passes through them."""
    F2 = GF(P**2, "b")
    model = CURVE.change_ring(F2)
    marks = [(i, j, f.change_ring(F2)) for (i, j), f in sorted(MARKINGS.items())]
    coeffs = T.cubic_coefficients(BASIS, T6, TRIPLES)
    values = set()
    for row in sorted(set(fixed_lines.rational_lines(coeffs))):
        star = T.edge_coordinates(matrix(K, 2, 5, row).change_ring(F2), marks, model, CHART)
        star = [CURVE(0) if Q.is_zero() else CURVE([K(c) for c in Q.xy()]) for Q in star]
        zero = [k for k in range(5) if star[k].is_zero()]
        for a_, b_ in permutations(zero, 2):
            rest = [k for k in range(5) if k not in (a_, b_)]
            values.update(star[k] for k in rest)
            for c_, d_ in permutations(rest, 2):
                for alpha, beta in AUT.values():
                    Q = star[c_]
                    values.add(star[d_] - (CURVE(alpha * Q[0], beta * Q[1]) if not Q.is_zero() else Q))
    return values


SPECIAL = special_values()
_T = min((Q for Q in CURVE.points() if not Q.is_zero() and not (2 * Q).is_zero()
           and Q not in SPECIAL and 2 * Q not in SPECIAL), key=lambda Q: tuple(map(int, Q.xy())))
POINTS = {"T": _T, "2T": 2 * _T}
DEGREE = {"id": 1, "i": 1, "-i": 1}
H1 = {"i": [[0, -1], [1, 0]], "-i": [[0, 1], [-1, 0]]}


# ---------------------------------------------------------------- incidence equations
def chord_equations(L, forms, xp, yp):
    """The two conic incidences of the line add to (xp, yp) on the model.

    Independent of the original evaluator: both incidences and (xp, -yp) lie on one line
    y = m (x - xp) - yp.  Cleared of the chart denominator w this says that
    A - m B is proportional to the incidence quadratic q^2 - v w for some m, i.e. the
    coefficient vectors of A, B and q^2 - v w are linearly dependent.
    """
    xs, xc, ys = CHART
    R = L.base_ring()
    lam = PolynomialRing(R, "lam").gen()
    rows = (L * forms.change_ring(R)).rows()
    v, w, q, y, h = [rows[0][i] * lam + rows[1][i] for i in range(5)]
    quad = q * q - v * w
    A = ys * (h * w + q * y) + yp * w * w
    B = (xs * v + xc * w - xp * w) * w
    M = matrix(R, [[A[i] for i in range(3)], [B[i] for i in range(3)], [quad[i] for i in range(3)]])
    # Lines meeting the plane w = q = 0 have an incidence at the chart's infinity, where
    # the condition is empty; exclude them.
    meets = rows[0][1] * rows[1][2] - rows[1][1] * rows[0][2]
    # The line through two incidences meets B again only in -(sum); exclude the other two
    # branches, where (xp, -yp) is an incidence itself: the resultant of x - xp and quad.
    # Together the two guards also make B and q^2 - v w independent.
    lin = xs * v + xc * w - xp * w
    al, be = lin[1], lin[0]
    d = [quad[i] for i in range(3)]
    res = d[2] * be**2 - d[1] * al * be + d[0] * al**2
    same_x = rows[0][0] * rows[1][1] - rows[1][0] * rows[0][1]
    return [M.det()], [meets, res, same_x]


def incidence_data(L, forms):
    """Incidence quadratic and the functions w^2, x w^2, y w^2, x^2 w^2 on the line."""
    xs, xc, ys = CHART
    R = L.base_ring()
    lam = PolynomialRing(R, "lam").gen()
    rows = (L * forms.change_ring(R)).rows()
    v, w, q, y, h = [rows[0][i] * lam + rows[1][i] for i in range(5)]
    quad = q * q - v * w
    N = xs * v + xc * w
    meets = rows[0][1] * rows[1][2] - rows[1][1] * rows[0][2]
    return quad, [w * w, N * w, ys * (h * w + q * y), N * N], meets


def graph_equation(L, forms_a, forms_b, alpha, beta):
    """f_b = phi(f_a) for the automorphism phi(x, y) = (alpha x, beta y).

    Independent of the original evaluator: the incidences P1', P2' of edge b and the points
    -phi(P1), -phi(P2) for the incidences of edge a add to O, i.e. some nonzero
    g = c0 + c1 x + c2 y + c3 x^2 in L(4 O) vanishes on all four.  Vanishing on the two
    incidences of an edge is "g w^2 is a multiple of the incidence quadratic", two linear
    conditions on c (remainder modulo the quadratic, scaled by its leading coefficient);
    the four conditions are dependent exactly when det = 0.
    """
    rows, lead = [], []
    for forms, scale in ((forms_b, (1, 1, 1, 1)), (forms_a, (1, alpha, -beta, 1))):
        quad, funcs, meets = incidence_data(L, forms)
        Q = [quad[i] for i in range(3)]
        G = [[sc * f[i] for i in range(3)] for sc, f in zip(scale, funcs)]
        rows.append([Q[2] * g[1] - g[2] * Q[1] for g in G])
        rows.append([Q[2] * g[0] - g[2] * Q[0] for g in G])
        lead += [Q[2], meets]
    return matrix(L.base_ring(), rows).det(), lead


def build(conds, pass_=0):
    """conds: tuple of atoms
    ('E', i, j, sgn, T): f_i - f_j = sgn*T with T in POINTS (f_5 = 0, i < j);
    ('G', kind, a, b): f_b = kind(f_a) for an automorphism kind in AUT.
    One Rabinowitsch variable per atom excludes that atom's degenerate loci.
    """
    names = ["a1", "a2", "a3", "b1", "b2", "b3"] + [f"z{n}" for n in range(len(conds))]
    R = PolynomialRing(K, names, order="degrevlex")
    var = dict(zip(names, R.gens()))
    g = R.gens()
    marks, perm = chart_data(pass_)
    L = matrix(R, [[1, 0, g[0], g[1], g[2]], [0, 1, g[3], g[4], g[5]]]) * perm.change_ring(R)
    lam, mu = PolynomialRing(R, "lam,mu").gens()
    pt = (vector([lam, mu]) * L) * BASIS.change_ring(R)
    cubic = sum(c**3 for c in pt) + T6 * sum(pt[i] * pt[j] * pt[k] for i, j, k in TRIPLES)
    eqs = [R(cubic.coefficient({lam: 3 - e, mu: e})) for e in range(4)]
    for n, c in enumerate(conds):
        if c[0] == "E":
            _, i, j, sgn, name = c
            assert i < j
            target = sgn * POINTS[name]
            new, lead = chord_equations(L, marks[i, j], R(target[0]), R(target[1]))
            lead = lead[:2]  # a fixed target needs no same-abscissa guard
        else:
            _, kind, a, b = c
            alpha, beta = AUT[kind]
            eq, lead = graph_equation(L, marks[a, 5], marks[b, 5], alpha, beta)
            new = [eq]
        guard = R.one()
        for f in lead:
            guard *= f
        eqs += new + [var[f"z{n}"] * guard - 1]
    return R, eqs


# ---------------------------------------------------------------- msolve and closed points
def solve(conds, work, pass_=0):
    """Reduced grevlex Groebner basis from msolve (cached by the system's hash)."""
    R, eqs = build(conds, pass_)
    text = (",".join(R.variable_names()) + "\n" + str(P) + "\n"
            + ",\n".join(str(e).replace(" ", "") for e in eqs) + "\n")
    key = hashlib.sha256(text.encode()).hexdigest()[:20]
    src, out = work / f"{key}.ms", work / f"{key}.gb"
    if not out.exists() or not out.stat().st_size:
        src.write_text(text)
        cmd = ["prlimit", f"--as={6 * 2**30}", "msolve", "-t", "2", "-g", "2",
               "-f", str(src), "-o", str(out) + ".tmp"]
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, timeout=7200)
        os.replace(str(out) + ".tmp", out)
    body = "".join(l for l in out.read_text().splitlines() if not l.startswith("#"))
    body = body.strip().rstrip(":").strip()
    assert body.startswith("[") and body.endswith("]")
    gb = [R(t) for t in body[1:-1].split(",")]
    return R, eqs, gb, key


def multiplication_matrices(R, gb):
    """Normal basis of R/I and the matrices of multiplication by each variable."""
    J = R.ideal(gb)
    assert R.ideal([g.lm() for g in gb]).dimension() <= 0, "positive-dimensional system"
    G = J.groebner_basis()
    basis = J.normal_basis()
    N = len(basis)
    index = {m: i for i, m in enumerate(basis)}
    mats = []
    for x in R.gens():
        Mx = matrix(K, N, N, sparse=False)
        for col, b in enumerate(basis):
            prod_ = x * b
            if prod_ in index:
                Mx[index[prod_], col] = 1
                continue
            f = prod_.reduce(G)
            for c, m in zip(f.coefficients(), f.monomials()):
                Mx[index[m], col] = c
        mats.append(Mx)
    unit = vector(K, [K(1) if m == 1 else K(0) for m in basis])
    return basis, mats, unit


def split_blocks(mats, rng, tries=8):
    """Common primary decomposition of commuting matrices by random linear forms."""
    N = mats[0].nrows()
    blocks = [matrix(K, N, N, 1)]  # column bases of invariant subspaces
    done = []
    while blocks:
        W = blocks.pop()
        # restricted matrices: solve W * m = M * W
        restricted = [W.solve_right(Mx * W) for Mx in mats]
        split = False
        for _ in range(tries):
            form = [K(rng.randrange(P)) for _ in mats]
            m = sum((c * r for c, r in zip(form, restricted)), matrix(K, W.ncols(), W.ncols()))
            factors = m.charpoly("T").factor()
            if len(factors) > 1:
                for phi, e in factors:
                    kern = (phi(m)**e).right_kernel_matrix().transpose()
                    blocks.append(W * kern)
                split = True
                break
        if not split:
            done.append((W, restricted))
    return done


def block_point(restricted, e, dim, rng, eqs):
    form = [K(rng.randrange(1, P)) for _ in restricted]
    m = sum((c * r for c, r in zip(form, restricted)), matrix(K, dim, dim))
    phi = m.charpoly("T").factor()[0][0]
    d = phi.degree()
    if dim == d:
        powers, mell = restricted, m
    else:
        k = 1
        while (P**d)**k < dim:
            k += 1
        Q = (P**d)**k
        powers, mell = [r**Q for r in restricted], m**Q
    krylov = [e]
    for _ in range(d - 1):
        krylov.append(mell * krylov[-1])
    Kmat = matrix(K, krylov).transpose()
    F = GF(P**(2 * d), "r")
    root = phi.change_ring(F).roots()[0][0]
    vals = []
    for r in powers:
        c = Kmat.solve_right(r * e)  # ValueError if the form misses the residue field
        vals.append(sum(F(ci) * root**i for i, ci in enumerate(c)))
    if sum(f * v for f, v in zip(form, vals)) != root or any(eq(*vals) for eq in eqs):
        raise ValueError("inconsistent block point")
    if dim % d:
        raise ValueError("residue degree does not divide the block")
    return d, F, vals


def closed_points(R, eqs, gb):
    """Split R/I into local blocks; return (degree, field, point, multiplicity) per block.

    Each block is primary for every random linear form tried.  Its residue field is
    generated by the semisimple part of a random form (power q^k of it), and every
    coordinate is the matching polynomial in that generator.  Points are checked by
    substitution into all equations.
    """
    import random
    rng = random.Random(1322)
    basis, mats, unit = multiplication_matrices(R, gb)
    N = len(basis)
    if N == 0:
        return []
    blocks = split_blocks(mats, rng)
    Wall = matrix(K, N, 0)
    for W, _ in blocks:
        Wall = Wall.augment(W)
    assert Wall.rank() == N
    coeff = Wall.solve_right(unit)
    points = []
    pos = 0
    for W, restricted in blocks:
        dim = W.ncols()
        e = coeff[pos:pos + dim]
        pos += dim
        for attempt in range(10):
            try:
                d, F, vals = block_point(restricted, e, dim, rng, eqs)
                break
            except ValueError:
                continue
        else:
            raise ArithmeticError("no residue-field generator found")
        points.append((d, F, vals, dim // d))
    assert sum(d * mult for d, _, _, mult in points) == N
    return points


def frob(pt, model):
    return model([c**P for c in pt.xy()]) if not pt.is_zero() else pt


def edge_value(star, i, j):
    return star[i] - (star[j] if j < 5 else star[0].curve()(0))


def genuine(conds, star, model):
    """Re-check every condition with the original incidence evaluator."""
    for c in conds:
        if c[0] == "E":
            _, i, j, sgn, name = c
            if edge_value(star, i, j) != sgn * model(POINTS[name]):
                return False
        else:
            kind, a, b = c[1:4]
            alpha, beta = AUT[kind]
            Q = star[a]
            image = model(alpha * Q[0], beta * Q[1]) if not Q.is_zero() else Q
            if star[b] != image:
                return False
    return True


def edge_point(R, L, forms):
    """x, y of the sum of the two conic incidences, as rational functions on the chart."""
    xs, xc, ys = CHART
    Fr = R.fraction_field()
    rows = (L * forms.change_ring(R)).rows()
    lam = PolynomialRing(Fr, "lam").gen()
    v, w, q, y, h = [rows[0][i] * lam + rows[1][i] for i in range(5)]
    quad = q * q - v * w
    winv = w.inverse_mod(quad)
    X = ((xs * v + xc * w) * winv) % quad
    Y = (ys * (h * w + q * y) * winv * winv) % quad
    slope = Y[1] / X[1]
    xsum = slope**2 - 2 * X[0] + X[1] * quad[1] / quad[2]
    return xsum, -(slope * xsum + Y[0] - slope * X[0])


def transverse(conds, F, vals, pass_, star):
    """Whether the two divisors meet transversally on S at a point (local equations from
    the rational edge maps; their differentials restricted to the tangent plane of S)."""
    _, perm = chart_data(pass_)
    R = PolynomialRing(F, ["t%d" % k for k in range(6)])
    t = R.gens()
    L = matrix(R, [[1, 0, t[0], t[1], t[2]], [0, 1, t[3], t[4], t[5]]]) * perm.change_ring(R)
    lam, mu = PolynomialRing(R, "lam,mu").gens()
    pt = (vector([lam, mu]) * L) * BASIS.change_ring(R)
    cubic = sum(c**3 for c in pt) + T6 * sum(pt[i] * pt[j] * pt[k] for i, j, k in TRIPLES)
    cubics = [R(cubic.coefficient({lam: 3 - e, mu: e})) for e in range(4)]
    point = list(vals[:6])
    jac = matrix(F, [[c.derivative(x)(*point) for x in t] for c in cubics])
    tangent = jac.right_kernel_matrix()
    assert tangent.nrows() == 2
    grads = []
    for c in conds:
        if c[0] == "E":
            _, i, j, sgn, name = c
            X, Y = edge_point(R, L, MARKINGS[i, j])
            P0 = sgn * POINTS[name]
            h = X - P0[0] if P0[1] != 0 else Y
        else:
            _, kind, a, b = c
            alpha, beta = AUT[kind]
            Xa, Ya = edge_point(R, L, MARKINGS[a, 5])
            Xb, Yb = edge_point(R, L, MARKINGS[b, 5])
            h = Xb - alpha * Xa if star[b][1] != 0 else Yb - beta * Ya
        num, den = h.numerator(), h.denominator()
        if den(*point) == 0 or num(*point) != 0:
            return None
        grads.append(vector(F, [num.derivative(x)(*point) for x in t]) / den(*point))
    return (matrix(F, grads) * tangent.transpose()).det() != 0


def orbit_key(line, d):
    """Canonical name of a closed point of the Grassmannian: its Frobenius orbit of echelon forms."""
    keys = []
    for _ in range(d):
        keys.append(str(line.echelon_form().list()))
        line = line.apply_map(lambda c: c**P)
    return min(keys)


def evaluate(conds, work, expected=None):
    """Genuine closed points of the zero-cycle, united over solving passes.

    A pass may miss points on its guard loci (chart infinity, lines meeting the plane
    w = q = 0 of an edge chart); further passes change the marking used for every edge
    and the line chart until the number of points reaches the intersection number.
    """
    if expected is None:
        expected = expected_count(conds)
    found = {}
    passes = []
    nonreduced = []
    for pass_ in range(PASSES):
        R, eqs, gb, key = solve(conds, work, pass_)
        pts = closed_points(R, eqs, gb)
        _, perm = chart_data(pass_)
        rejected, new = {}, 0
        for d, F, vals, mult in pts:
            model = CURVE.change_ring(F)
            marks = [(i, j, f.change_ring(F)) for (i, j), f in sorted(MARKINGS.items())]
            line = matrix(F, [[1, 0] + vals[0:3], [0, 1] + vals[3:6]]) * perm.change_ring(F)
            star = T.edge_coordinates(line, marks, model, CHART)  # original evaluator
            if not genuine(conds, star, model):
                rejected[d, mult] = rejected.get((d, mult), 0) + 1
                continue
            if mult == 1:
                J = matrix(F, [[e.derivative(x)(*vals) for x in R.gens()] for e in eqs])
                assert J.rank() == R.ngens()  # simple point: intersection multiplicity one
            else:
                name0 = orbit_key(line, d)
                if name0 not in found:
                    ok = transverse(conds, F, vals, pass_, star)
                    nonreduced.append({"degree": int(d), "solver_length": int(mult),
                                       "transverse_on_S": ok, "pass": pass_})
                    if ok:
                        mult = 1  # the solved scheme is non-reduced there; S is not
            name = orbit_key(line, d)
            if name in found:
                continue
            traces = []
            for e in range(5):
                value, acc = star[e], model(0)
                for _ in range(d):
                    acc += value
                    value = frob(value, model)
                assert value == star[e]  # defined over the residue field of degree d
                traces.append(CURVE([K(c) for c in acc.xy()]) if not acc.is_zero() else CURVE(0))
            found[name] = (d, [mult * Q for Q in traces], mult)
            new += 1
        passes.append({"pass": pass_, "key": key, "new_closed_points": new,
                       "rejected_degree_multiplicity": sorted([list(k) + [v]
                                                               for k, v in rejected.items()])})
        count = int(sum(d * m for d, _, m in found.values()))
        if count >= expected:
            break
    total = [sum((tr[e] for _, tr, _ in found.values()), CURVE(0)) for e in range(5)]
    degrees = {}
    for d, _, m in found.values():
        if m == 1:
            degrees[int(d)] = degrees.get(int(d), 0) + 1
    return {"count": count, "expected": expected, "nonreduced_genuine_points": nonreduced,
            "closed_point_degrees": dict(sorted(degrees.items())), "passes": passes,
            "trace_logs": [LOG[tuple(map(int, Q))] for Q in total]}


# ---------------------------------------------------------------- expected degrees
def expected_count(conds):
    """Intersection number from the fourfold pairing 4*I_0 (completeness check only)."""
    import degree_check as dc
    dc.selftest(P, TRACE)
    classes = []
    for c in conds:
        if c[0] == "E":
            classes.append(dc.edge_pt(c[1], c[2]))
        else:
            _, kind, a, b = c[:4]
            classes.append(dc.graph(a, b, DEGREE[kind], H1[kind]))
    value = dc.integ(dc.mul(classes[0], classes[1]))
    assert value == int(value)
    return int(value)


# ---------------------------------------------------------------- symmetry and assembly
def E(i, j, sgn, name):
    """Atom f_i - f_j = sgn*T (f_5 = 0), normalized to i < j."""
    return ("E", i, j, sgn, name) if i < j else ("E", j, i, -sgn, name)


def act(g, atom):
    if atom[0] == "E":
        return E(g[atom[1]], g[atom[2]], atom[3], atom[4])
    return (atom[0], atom[1], g[atom[2]], g[atom[3]]) + tuple(atom[4:])


def canonical(conds):
    """Return (rep, g) with rep = g.conds minimal; then alb f_e(conds) = alb f_{g e}(rep).

    Uses f_i(g L) = f_{g(i)}(L) for the ten markings fixing label 5 (checked in
    symmetry_check on every rational line and on recomputed orbit members).
    """
    best = None
    for g in STAB:
        image = tuple(sorted(act(g, c) for c in conds))
        if best is None or image < best[0]:
            best = (image, g)
    return best


def fibre(i, j, coeff):
    """coeff * (f_i - f_j)^*[O], with [O] ~ 2[T] - [2T]."""
    return [(2 * coeff, E(i, j, 1, "T")), (-coeff, E(i, j, 1, "2T"))]


def additivity_terms():
    """Theorem-of-the-cube step used to express D_F: D_i + D_{-i} = D_0 = 0, i.e. as divisor
    classes Gamma_i + Gamma_{-i} = 2 Z_b + 2 Z_a; both sides are cut with a fibre f_k = T."""
    for (a, b, k, name) in [(0, 1, 2, "T"), (2, 0, 4, "2T"), (1, 3, 2, "2T"), (4, 3, 0, "T")]:
        cut = E(k, 5, 1, name)
        lhs = [(1, ("G", "i", a, b)), (1, ("G", "-i", a, b))]
        rhs = fibre(b, 5, 2) + fibre(a, 5, 2)
        yield (a, b, k, name), [(c, (atom, cut)) for c, atom in lhs], \
            [(c, (atom, cut)) for c, atom in rhs]


def value(values, conds, e):
    rep, g = canonical(conds)
    return values[rep]["trace_logs"][g[e]]


def evaluate_all(reps, work, log):
    values = {}
    for rep in sorted(reps):
        t0 = time.time()
        try:
            out = evaluate(rep, work)
        except AssertionError as err:
            out = {"count": None, "expected": expected_count(rep), "error": str(err)}
        unresolved = [p for p in out.get("nonreduced_genuine_points", [])
                      if not p["transverse_on_S"]]
        out["closed"] = out["count"] == out["expected"] and not unresolved
        out["seconds"] = round(time.time() - t0, 1)
        values[rep] = out
        log(f"{len(values)}/{len(reps)} {rep} {out['count']}/{out['expected']} "
            f"closed={out['closed']} {out['seconds']}s")
    return values


def symmetry_check(work, values, log):
    """f_i(gL) = f_{g(i)}(L) on all rational lines, and direct recomputation of orbit members."""
    coeffs = T.cubic_coefficients(BASIS, T6, TRIPLES)
    lines = sorted(set(fixed_lines.rational_lines(coeffs)))
    F2 = GF(P**2, "b")
    model = CURVE.change_ring(F2)
    marks = [(i, j, f.change_ring(F2)) for (i, j), f in sorted(MARKINGS.items())]
    star = lambda m: T.edge_coordinates(m.change_ring(F2), marks, model, CHART)  # noqa: E731
    for line in lines:
        m = matrix(K, 2, 5, line)
        six = m * BASIS
        base = star(m)
        for g in STAB:
            moved = matrix(K, [[r[g[i]] for i in range(6)] for r in six.rows()])
            gm = moved.matrix_from_columns(range(5))
            assert gm * BASIS == moved
            assert star(gm) == [base[g[i]] for i in range(5)]
    checks = []
    for conds in SYMMETRY_SAMPLES:
        conds = tuple(sorted(conds))
        rep, g = canonical(conds)
        if rep == conds:
            continue
        if not values[rep]["closed"]:
            continue
        direct = evaluate(conds, work)
        ok = all(direct["trace_logs"][e] == value(values, conds, e) for e in range(5))
        assert ok and direct["count"] == values[rep]["count"]
        checks.append({"conds": [list(c) for c in conds], "representative": [list(c) for c in rep],
                       "count": direct["count"], "trace_logs": direct["trace_logs"]})
    log(f"symmetry: {len(lines)} rational lines, {len(checks)} orbit members recomputed")
    return {"rational_lines": len(lines), "recomputed_orbit_members": checks}


def prediction():
    """The existing fixed-line/arithmetic-diagonal method (original code) for the same data.

    Same steps as twist_fixed_lines.evaluation; only the logarithm table differs, because
    B(F_61) is not cyclic: points are logged through their ell-primary component.
    """
    row = detector_rows.reduce_equations(P, ELL)
    fixed_lines.PRIME = P
    reps = fixed_lines.class_representatives()
    data = [T.fixed_class(g, P, K(S0), DIV, TRIPLES, CURVE, LOG) for g in reps[1:]]
    values = [[v % ELL for v in r["logs"]] for r in data]
    u, v, a, b, w = values[0][0], values[0][2], values[1][0], values[2][0], values[3][0]
    assert values == [[u, u, v, v, 0], [a, 0, 0, 0, 0], [b, 0, 0, 0, 0], [w, w, w, 0, 0]]
    raw = vector(GF(ELL), [u, v, a, b, w])
    assert all(raw.dot_product(vector(GF(ELL), r)) == 0 for r in row["raw_relations"])
    # 8 = 2 (surface minus inverse surface) * 4 (scale of the fourfold pairing).
    residue = int(8 * raw.dot_product(vector(GF(ELL), row["raw_to_unit_graph"])))
    return {"shadow_log_mod_ell": residue, "raw_mod_ell": list(map(int, raw)),
            "detector_row": row,
            "fixed_classes": [{k: c[k] for k in ("permutation", "count", "closed_points", "logs")}
                              for c in data]}


SYMMETRY_SAMPLES = [(("G", "i", 3, 2), ("E", 0, 5, 1, "2T")),
                    (("E", 1, 4, -1, "2T"), ("E", 2, 5, 1, "T"))]

# Pairs of divisor classes on S whose zero-cycles are solved exactly.  Each count is
# compared with the intersection number from the unit-scale form times four.
PANEL = [
    ("two star fibres", (("E", 0, 5, 1, "T"), ("E", 1, 5, 1, "2T"))),
    ("disjoint edge fibres (calibration pair)", (("E", 0, 1, 1, "T"), ("E", 2, 3, 1, "2T"))),
    ("edge fibres sharing a label", (("E", 0, 1, 1, "T"), ("E", 1, 2, 1, "2T"))),
    ("edge and star fibre, disjoint", (("E", 0, 1, 1, "T"), ("E", 2, 5, 1, "2T"))),
    ("edge and star fibre, sharing a label", (("E", 0, 1, 1, "T"), ("E", 0, 5, 1, "2T"))),
    ("graph of i and a star fibre", (("G", "i", 0, 1), ("E", 2, 5, 1, "T"))),
    ("graph of -i and a star fibre", (("G", "-i", 0, 1), ("E", 2, 5, 1, "T"))),
    ("graph of i and its own source fibre", (("G", "i", 0, 1), ("E", 0, 5, 1, "T"))),
    ("graph of i and a disjoint edge fibre", (("G", "i", 0, 1), ("E", 2, 3, 1, "2T"))),
]


def obstruction():
    """Data on the graph-graph cycles that were not solved (see the report)."""
    import degree_check as dc
    frob = [[0, -P], [1, TRACE]]
    star_zero_lines = []
    F2 = GF(P**2, "b")
    model = CURVE.change_ring(F2)
    marks = [(i, j, f.change_ring(F2)) for (i, j), f in sorted(MARKINGS.items())]
    for row in sorted(set(fixed_lines.rational_lines(T.cubic_coefficients(BASIS, T6, TRIPLES)))):
        star = T.edge_coordinates(matrix(K, 2, 5, row).change_ring(F2), marks, model, CHART)
        zero = [k for k in range(5) if star[k].is_zero()]
        if len(zero) == 4:
            e = next(k for k in range(5) if k not in zero)
            Q = CURVE([K(c) for c in star[e].xy()])
            star_zero_lines.append({"line": list(map(int, row)), "nonzero_star": e,
                                    "value": list(map(int, Q.xy())), "log": LOG[tuple(map(int, Q))]})
    return {
        "intersection_numbers": {
            "Gamma_F(01).Gamma_F(23) at p=61": int(dc.integ(dc.mul(dc.graph(0, 1, P, frob),
                                                                    dc.graph(2, 3, P, frob)))),
            "Gamma_i(01).Gamma_i(23)": int(dc.integ(dc.mul(dc.graph(0, 1, 1, H1["i"]),
                                                            dc.graph(2, 3, 1, H1["i"]))))},
        "rational_lines_with_four_vanishing_star_maps": star_zero_lines}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=os.environ.get("K4_WORK", "k4-work"))
    args = ap.parse_args()
    work = Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    log = lambda m: print(m, file=sys.stderr, flush=True)  # noqa: E731
    t0 = time.time()
    pred = prediction()
    log(f"prediction {pred['shadow_log_mod_ell']} ({time.time() - t0:.0f}s)")
    reps = {canonical(tuple(sorted(c)))[0] for _, c in PANEL}
    checks = list(additivity_terms())
    for _, lhs, rhs in checks:
        reps |= {canonical(tuple(sorted(pair)))[0] for _, pair in lhs + rhs}
    reps |= {canonical(tuple(sorted(c)))[0] for c in SYMMETRY_SAMPLES}
    values = evaluate_all(reps, work, log)
    panel = []
    for label, conds in PANEL:
        rep, g = canonical(tuple(sorted(conds)))
        v = values[rep]
        row = {"pair": label, "atoms": [list(c) for c in conds], "points": v["count"],
               "intersection_number": v["expected"], "closed": v["closed"]}
        if v["closed"]:
            row["closed_point_degrees"] = v["closed_point_degrees"]
            row["pushforward_logs"] = [v["trace_logs"][g[e]] for e in range(5)]
        panel.append(row)
    additivity = []
    for key, lhs, rhs in checks:
        if not all(values[canonical(tuple(sorted(p)))[0]]["closed"] for _, p in lhs + rhs):
            additivity.append({"graph": list(key[:2]), "fibre": list(key[2:]), "closed": False})
            continue
        l_ = [sum(c * value(values, tuple(sorted(p)), e) for c, p in lhs) % ELL for e in range(5)]
        r_ = [sum(c * value(values, tuple(sorted(p)), e) for c, p in rhs) % ELL for e in range(5)]
        additivity.append({"graph": list(key[:2]), "fibre": list(key[2:]), "closed": True,
                           "graphs_i_plus_minus_i": l_, "axis_fibres": r_, "agree": l_ == r_})
    symmetry = symmetry_check(work, values, log)
    systems = sorted(([list(map(list, rep)), {k: v for k, v in out.items() if k != "seconds"}]
                      for rep, out in values.items()), key=str)
    print(json.dumps({
        "prime": P, "ell": ELL, "marking_s": S0, "pencil_t": int(T6), "chart_divisor": DIV,
        "curve_a4_a6": [int(CURVE.a4()), int(CURVE.a6())], "curve_order": ORDER,
        "frobenius_trace": TRACE, "ell_generator": list(map(int, GEN.xy())), "iota": IOTA,
        "frobenius_decomposition": "F = 5 + 6 i, i(x,y) = (-x, iota*y)",
        "fibre_points": {k: list(map(int, v.xy())) for k, v in POINTS.items()},
        "prediction": pred, "panel": panel, "additivity_checks": additivity,
        "symmetry_check": symmetry, "obstruction": obstruction(),
        "solved_systems": systems},
        indent=1, sort_keys=True, default=int))


if __name__ == "__main__":
    main()
