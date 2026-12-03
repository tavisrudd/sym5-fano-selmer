"""K2: local classes of the two kernel units of the 176c2 descent at good primes.

For each prime p the residual Galois action on E[7] is trivial over F_q,
q = p^f.  The 48 embeddings of the marked degree-48 field M into F_q are
labelled by lines and lifts exactly as in original Marking.split_roots, with a
torsion basis adapted to Frobenius: P1 is the lexicographically first point
of order seven in E(F_p) on the minimal model (the graph-functional
generator), and P2 spans the other Frobenius eigenline.  The seventh-power
residue logs give the value at Frob_q of each Kummer class in the induced
module I.  For a kernel class this must be a degree-five polynomial
evaluation (moment zero); its coefficients are the class at Frob_q in
Sym^5 W^v eps^3, and the X^2 Y^3 coefficient is the i=2 Frobenius-fixed
coordinate selected by the graph functional.

Usage (from the repository root):
  sage -python k2_descent_rows.py > k2_descent_rows.json
"""

import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ORIG = HERE
sys.path.insert(0, str(ORIG))

from sage.all import (EllipticCurve, GF, Matrix, ZZ, lcm, pari, prod,  # noqa: E402
                      PolynomialRing, set_random_seed, vector)

from selmer_descent_rows import WEIGHTS, Marking, OrdinaryRow, horner, split_moment  # noqa: E402

CURVE = [0, -1, 0, -77, 289]
F7 = GF(7)
# Primes with 7 || #E(F_p) and p != 1 mod 7: the graph functional is defined.
GRAPH_PRIMES = [19, 23, 41, 59, 97, 101, 103, 131, 139, 283, 313, 349, 383, 647, 653]
# Primes where E[7] is rational over F_p (moment checks only).
SPLIT_PRIMES = [65731, 67033, 88607]
# Polynomial evaluation at the eight lines (1,t), (0,1); coefficient b multiplies X^(5-b) Y^b.
LINES = [(1, t) for t in range(7)] + [(0, 1)]
EVALUATION = Matrix(F7, [[x**(5-b) * y**b for b in range(6)] for x, y in LINES])


def global_units(marked):
    field = marked.field
    nf = pari.nfinit(pari(field.defining_polynomial()))
    coordinates = json.loads((ORIG / "selmer_unit_coordinates.json").read_text())
    units = []
    for vector_ in coordinates:
        value = nf.nfbasistoalg(pari.Col([ZZ(x) for x in vector_])).lift()
        assert nf.nfeltnorm(value) == 1
        units.append(field(list(reversed(value.Vec().python()))))
    return units


def split_roots_q(marked, k, first, second, power_basis=True):
    """original Marking.split_roots over an arbitrary finite field k containing E[7].

    Also returns the images (a, b, c) of the three tower generators at each of
    the 48 labelled embeddings.  With power_basis=False the images of the
    absolute generator z are not formed (p may divide the index of Z[z])."""
    curve = first.curve()
    pairing = first.weil_pairing(second, 7)
    assert pairing.multiplicative_order() == 7
    polynomials = PolynomialRing(k, "x")
    variable = polynomials.gen()
    octic_roots = marked.octic.defining_polynomial().change_ring(k).roots(multiplicities=False)
    dual_kernel = marked.isogeny.dual().kernel_polynomial()
    by_line, triples = [], []
    for i in range(8):
        point, complement = (first + i*second, second) if i < 7 else (second, -first)
        kernel = prod(variable - (j*point)[0] for j in (1, 2, 3))
        a, = [a for a in octic_roots
              if polynomials([horner(v.list(), a) for v in marked.kernel.list()]) == kernel]
        isogeny = curve.isogeny(kernel)
        roots, line_triples = [], []
        for j in range(6):
            scale = (3**j) % 7
            generator = scale*point
            other = pow(scale, -1, 7)*complement
            assert generator.weil_pairing(other, 7) == pairing
            c = prod((m*generator)[1] for m in (1, 2, 3))
            b = isogeny(other)[0]
            assert c*c == horner(marked.d.list(), a)
            assert horner([horner(v.list(), a) for v in dual_kernel.list()], b) == 0
            line_triples.append((a, b, c))
            if power_basis:
                roots.append(tower_value(marked.relative_z, (a, b, c)))
        triples.append(line_triples)
        if power_basis:
            polynomial = marked.field.defining_polynomial().change_ring(k)
            assert all(polynomial(root) == 0 for root in roots)
            assert roots == [horner(v.list(), roots[0]) for v in marked.conjugates]
            by_line.append(roots)
    assert len({t for line in triples for t in line}) == 48
    if power_basis:
        assert len({root for line in by_line for root in line}) == 48
    return pairing, by_line, triples


def tower_value(relative, triple):
    """Evaluate an element of the relative tower M/M_3/K at generator images (a, b, c)."""
    a, b, c = triple
    coefficients = [horner([horner(v.list(), a) for v in row.list()], b)
                    for row in relative.list()]
    return horner(coefficients, c)


def tower_line_logs(relatives, pairing, triples):
    """Seventh-power residue logs at the 48 embeddings, projected as in split_moment."""
    q = int(pairing.parent().order())
    logs = {pairing**i: i for i in range(7)}
    out = []
    for relative in relatives:
        line_logs = []
        for line in triples:
            raw = [logs[tower_value(relative, t)**((q-1)//7)] for t in line]
            line_logs.append(sum(x*w for x, w in zip(raw, WEIGHTS)) % 7)
        out.append(line_logs)
    return out


def frobenius_basis(p):
    """P1: first order-7 point of E(F_p); P2: the other Frobenius eigenline over F_q."""
    f = next(n for n in range(1, 7) if pow(p, n, 7) == 1)
    small = EllipticCurve(GF(p), CURVE)
    assert small.cardinality() % 7 == 0 and small.cardinality() % 49 != 0
    g = min((P for P in small.points() if P.order() == 7), key=lambda P: tuple(map(int, P.xy())))
    k = GF(p**f, "a") if f > 1 else GF(p)
    curve = EllipticCurve(k, CURVE)
    first = curve(*g.xy())
    xs = curve.division_polynomial(7).roots(multiplicities=False)
    points = [P for x in xs for P in curve.lift_x(x, all=True)]
    assert len(points) == 48
    frob = lambda P: curve(P[0]**p, P[1]**p)  # noqa: E731
    other = next(P for P in points if first.weil_pairing(P, 7) != 1)
    second = frob(other) - other
    assert frob(second) == (p % 7)*second and frob(first) == first
    assert first.weil_pairing(second, 7) != 1
    return f, k, small, g, first, second


def model_denominator(marked, units):
    """Primes dividing it cannot be treated with the power-basis model of M."""
    from sage.all import lcm
    values = [c for v in marked.conjugates for c in v.list()]
    values += [c for u in units for c in u.list()]
    return lcm([c.denominator() for c in values])


def admissible(marked, denominator, p):
    if denominator % p == 0:
        return "p divides a power-basis denominator of the units or conjugation maps"
    if not marked.field.defining_polynomial().change_ring(GF(p)).is_squarefree():
        return "the degree-48 defining polynomial is not squarefree modulo p"
    return None


def coefficients_of(logs):
    """Solve EVALUATION * c = logs; None when the values are not a polynomial evaluation."""
    try:
        c = EVALUATION.solve_right(vector(F7, logs))
    except ValueError:
        return None
    return [int(x) for x in c]


def unit_line_logs(units, pairing, by_line):
    return [split_moment(u, pairing, by_line) for u in units]


def unit_root_factor(p):
    """u_p = (alpha-1)/7 mod 7 for the unit root alpha = 1 mod 7: (N_p/7)/(p-1)."""
    n = EllipticCurve(GF(p), CURVE).cardinality()
    return int(F7(n // 7) / F7(p - 1))


def certificate():
    set_random_seed(0)
    marked = Marking(EllipticCurve(CURVE))
    units = global_units(marked)

    # Re-derive the two defining equations and their kernel on the four units.
    ordinary = OrdinaryRow(marked)
    ordinary_row = [ordinary.evaluate(u) for u in units]
    split_data = json.loads((ORIG / "selmer_descent_fields.json").read_text())
    bases = {c["p"]: c["torsion_basis_xy"] for c in split_data["split_primes"]}
    split_rows = {}
    for p in SPLIT_PRIMES:
        k = GF(p)
        curve = EllipticCurve(k, CURVE)
        first, second = [curve(x, y) for x, y in bases[p]]
        pairing, by_line, _ = split_roots_q(marked, k, first, second)
        split_rows[p] = unit_line_logs(units, pairing, by_line)
    recorded = json.loads((ORIG / "selmer_unit_basis.json").read_text())
    assert ordinary_row == [r["ordinary"] for r in recorded["units"]]
    assert [r["moment"] for r in split_rows[65731]] == [r["moment"] for r in recorded["units"]]
    equations = Matrix(F7, [[o, *r["moment"]] for o, r in zip(ordinary_row, split_rows[65731])])
    kernel = equations.left_kernel().basis_matrix().echelon_form()
    assert kernel.nrows() == 2
    kernel_vectors = [[int(x) for x in row] for row in kernel.rows()]

    def kernel_logs(per_unit):
        logs = Matrix(F7, [r["line_logs"] for r in per_unit])
        return [[int(x) for x in row] for row in (kernel * logs).rows()]

    moment = Matrix(F7, [[6, 6, 6, 6, 6, 6, 6, 0], [0, 6, 12, 18, 24, 30, 36, 6]]).transpose()
    split_checks = {}
    for p in SPLIT_PRIMES:
        logs = kernel_logs(split_rows[p])
        moments = [[int(x) for x in vector(F7, l) * moment] for l in logs]
        split_checks[str(p)] = {"kernel_line_logs": logs, "kernel_moments": moments,
                                "unit_moments": [r["moment"] for r in split_rows[p]]}

    rows = {}
    denominator = model_denominator(marked, units)
    to_tower = marked.field.structure()[0]
    relatives = [to_tower(u) for u in units]
    tower_denominator = lcm([c.denominator() for r in relatives for row in r.list()
                             for v in row.list() for c in v.list()])
    for p in SPLIT_PRIMES:
        assert admissible(marked, denominator, p) is None
    for p in GRAPH_PRIMES:
        if tower_denominator % p == 0:
            rows[str(p)] = {"excluded": "p divides a tower-coordinate denominator"}
            continue
        f, k, small, g, first, second = frobenius_basis(p)
        reason = admissible(marked, denominator, p)
        pairing, by_line, triples = split_roots_q(marked, k, first, second, reason is None)
        unit_logs = tower_line_logs(relatives, pairing, triples)
        if reason is None:
            # Second evaluation route: power basis of z, as in original split_moment.
            assert unit_logs == [r["line_logs"] for r in unit_line_logs(units, pairing, by_line)]
        logs = kernel_logs([{"line_logs": l} for l in unit_logs])
        coeffs = [coefficients_of(l) for l in logs]
        fixed = [b for b in range(6) if pow(p, (3 - b) % 6, 7) == 1]
        record = {"f": f, "p_mod_7": p % 7, "N_p": int(small.cardinality()),
                  "generator": list(map(int, g.xy())), "kernel_line_logs": logs,
                  "kernel_coefficients": coeffs, "frobenius_fixed_monomials_b": fixed,
                  "power_basis_route": reason is None}
        if reason is not None:
            record["power_basis_route_skipped"] = reason
        if all(c is not None for c in coeffs):
            # Frob_q-value is the norm of the Frob_p-value: only fixed monomials survive.
            record["norm_support_ok"] = all(c[b] == 0 for c in coeffs
                                            for b in range(6) if b not in fixed)
            u = unit_root_factor(p)
            scale = F7(p - 1)**2 / (F7(u) * F7(f))
            record["unit_root_factor_u"] = u
            record["c3"] = [c[3] for c in coeffs]
            record["nu"] = [int(scale * c[3]) for c in coeffs]
            # Basis-scaling control: the point c3 * P1 must not depend on the scalings.
            pairing2, _, triples2 = split_roots_q(marked, k, 2*first, 3*second, False)
            logs2 = kernel_logs([{"line_logs": l}
                                 for l in tower_line_logs(relatives, pairing2, triples2)])
            c2 = [coefficients_of(l) for l in logs2]
            record["rescaled_basis_c3"] = [None if c is None else c[3] for c in c2]
            record["rescaling_invariant"] = all(
                c is not None and F7(c[3]) * 2 == F7(c0[3]) for c, c0 in zip(c2, coeffs))
        rows[str(p)] = record
    return {"curve": CURVE, "ordinary_row": ordinary_row,
            "moment_row_65731": [r["moment"] for r in split_rows[65731]],
            "kernel_unit_exponents": kernel_vectors, "split_prime_checks": split_checks,
            "graph_prime_rows": rows}


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=1, sort_keys=True))
