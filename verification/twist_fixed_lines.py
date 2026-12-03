"""Evaluate the symmetric-fifth graph on the marked root at s=9, with s=3 as control."""
import json
from collections import Counter
from pathlib import Path
from runpy import run_path
import sys

from sage.all import EllipticCurve, GF, PolynomialRing, QQ, matrix, vector

from conjugate_pair import coefficients
from source_orbits import edge_image

HERE = Path(__file__).resolve().parent
SEED = HERE
sys.path.insert(0, str(SEED))
import fixed_lines


def descended_basis(g, p):
    """A basis of the marked hyperplane on which g times Frobenius fixes each vector."""
    degree = next(n for n in (1, 2, 3, 5) if all(iterate(g, i, n) == i for i in range(6)))
    field = GF(p**degree, name="a") if degree > 1 else GF(p)
    rows = []
    seen = set()
    for start in range(6):
        if start in seen:
            continue
        cycle = [start]
        while g[cycle[-1]] != start:
            cycle.append(g[cycle[-1]])
        seen.update(cycle)
        for j in range(len(cycle)):
            entry = field.gen()**j
            row = [field.zero()] * 6
            for i in cycle:
                row[i] = entry
                entry = entry**p
            rows.append(row)
    sums = matrix(GF(p), 1, 6, [int(sum(row)) for row in rows])
    basis = sums.right_kernel_matrix().change_ring(field) * matrix(field, rows)
    assert basis.rank() == 5 and all(sum(row) == 0 for row in basis)
    assert all(row[g[i]] == row[i]**p for row in basis for i in range(6))
    return degree, basis


def iterate(g, i, n):
    for _ in range(n):
        i = g[i]
    return i


def cubic_coefficients(basis, t, triples):
    ring = PolynomialRing(basis.base_ring(), names=("x0", "x1", "x2", "x3", "x4"))
    coords = vector(ring, ring.gens()) * basis
    cubic = sum(x**3 for x in coords) + t * sum(coords[i]*coords[j]*coords[k]
                                                 for i, j, k in triples)
    p = basis.base_ring().characteristic()
    assert all(c**p == c for c in cubic.coefficients())
    return [(tuple(exp), int(c)) for exp, c in cubic.dict().items()]


def edge_forms(row, t):
    a, b = (row[0]+row[1])/2, (row[2]+row[3])/2
    return [t*a+(t+3)*b, -(t+3)*a-3*b, t*(row[0]-row[1])/2,
            (row[2]-row[3])/2, (row[4]-row[5])/2]


def incidence_sum(first, second, model, chart):
    """Intersect a projective line with Q²=VW, including tangencies and infinity."""
    v, w, q, y, h = first
    V, W, Q, Y, H = second
    if v*W == V*w and v*Q == V*q and w*Q == W*q:
        return None
    linear = 2*q*Q-v*W-V*w
    constant, leading = q*q-v*w, Q*Q-V*W
    roots = []
    if leading:
        # The working field is quadratic over the field of definition of the line.
        delta = (linear**2-4*leading*constant).sqrt()
        roots = [(1, (-linear+delta)/(2*leading)), (1, (-linear-delta)/(2*leading))]
    elif linear:
        roots = [(0, 1), (1, -constant/linear)]
    else:
        assert constant
        roots = [(0, 1), (0, 1)]

    x_slope, x_const, y_scale = chart
    result = model(0)
    for a, b in roots:
        vw, ww, qw = a*v+b*V, a*w+b*W, a*q+b*Q
        assert qw*qw == vw*ww
        if ww:
            r = ((a*h+b*H)+(qw/ww)*(a*y+b*Y))/ww
            result += model(x_slope*vw/ww+x_const, y_scale*r)
    return result


def edge_coordinates(line, markings, model, chart):
    """Use every available unoriented edge; every extra edge must agree with the star."""
    edges = {}
    for i, j, forms in markings:
        pair = line * forms
        value = incidence_sum(*pair.rows(), model, chart)
        if value is not None:
            edges[i, j] = value
    offsets = {5: model(0)}
    for _ in range(5):
        for (i, j), value in edges.items():
            if j in offsets and i not in offsets:
                offsets[i] = offsets[j]+value
            if i in offsets and j not in offsets:
                offsets[j] = offsets[i]-value
    assert len(offsets) == 6
    assert all(offsets[i]-offsets[j] == value for (i, j), value in edges.items())
    return [offsets[i] for i in range(5)]


def quotient_chart(s, divisor):
    v = PolynomialRing(s.parent(), "v").gen()
    t = 6/(s-1)
    m = t*t+3*t+9
    a, b = (-3*v-t-3)/m, ((t+3)*v+t)/m
    f = -t*(a**3+a*a*b-2*a*b*b-b**3)+3*a*b*(a+b)-(3*a-t*b)*v/t**2
    assert f.degree() == 3 and f.discriminant() and f[0]
    scale = 18*(s*s+3)/(s-1)/divisor
    return scale**2*f[3], scale**2*f[2]/3, scale**3*f[3]


def fixed_class(g, p, s, divisor, triples, small, log_table,
                enumerate_lines=fixed_lines.rational_lines):
    degree, basis = descended_basis(g, p)
    field = basis.base_ring()
    split = GF(p**(2*degree), name="b")
    embed = field.embeddings(split)[0]
    big_basis = matrix(split, [[embed(c) for c in row] for row in basis])
    t = 6/(s-1)
    coeffs = cubic_coefficients(basis, t, triples)
    lines = set(enumerate_lines(coeffs))
    count = len(lines)
    trace = small.trace_of_frobenius()
    chi = sum(g[i] == i for i in range(6))-1
    chi2 = sum(g[g[i]] == i for i in range(6))-1
    expected = 1+p*p-(1+p)*trace*chi+(trace**2*chi**2-(trace**2-2*p)*chi2)/2
    assert count == expected

    markings = {}
    for h in fixed_lines.GROUP:
        i, j = h[4:]
        if i < j:
            markings[i, j] = matrix(split, [edge_forms([row[k] for k in h], t)
                                            for row in big_basis])
    markings = [(i, j, forms) for (i, j), forms in sorted(markings.items())]
    transform = fixed_lines.frobenius_matrix(basis)
    chart = quotient_chart(s, divisor)
    model = small.change_ring(split)
    family = EllipticCurve(split, coefficients(s*s)[0])
    total = [model(0) for _ in range(5)]
    lengths = Counter()
    compared = 0
    while lines:
        key = min(lines)
        point, length = key, 0
        while point in lines:
            lines.remove(point)
            moved = matrix(GF(p), 2, 5, point)*transform
            point = tuple(map(int, moved.echelon_form().list()))
            length += 1
        assert point == key and degree % length == 0
        lengths[length] += 1
        line = matrix(split, 2, 5, key)
        values = edge_coordinates(line, markings, model, chart)
        # On a transverse chart, recompute an edge by the relative polynomial chord.
        for h in fixed_lines.GROUP:
            i, j = h[4:]
            if i >= j:
                continue
            marked = (line*big_basis).matrix_from_columns(h)
            forms = matrix(split, [edge_forms(row, t) for row in marked])
            if forms[:, :2].det() and forms.matrix_from_columns([2, 1]).det():
                chord = edge_image(split(s), marked, family)
                star = values+[model(0)]
                edge = star[i]-star[j]
                if edge.is_zero():
                    expected_chord = family(0)
                else:
                    x, y = edge.xy()
                    expected_chord = family(divisor**2*x, divisor**3*y)
                assert chord == expected_chord
                compared += 1
                break
        initial = values
        for _ in range(length):
            total = [a+b for a, b in zip(total, values)]
            star = values+[model(0)]
            values = [model([c**p for c in P]) for P in values]
            assert values == [star[g[i]]-star[g[5]] for i in range(5)]
        assert values == initial
    assert compared and all(all(c**p == c for c in P) for P in total)
    return {"permutation": list(g), "count": count, "closed_points": dict(sorted(lengths.items())),
            "chord_checks": compared,
            "logs": [log_table[tuple(map(int, P))] for P in total]}


def evaluation(prime, ell, marking, divisor, triples):
    k = GF(prime)
    s = k(marking)
    a4, a6 = coefficients(s*s)[0]
    small = EllipticCurve(k, [a4/divisor**4, a6/divisor**6])
    if (prime, marking) == (29, 3):
        generator = small(0, 3)
    else:
        generator = min((P for P in small.points() if P.order() == small.cardinality()),
                        key=lambda P: tuple(map(int, P.xy())))
    order = int(small.cardinality())
    assert generator.order() == order and order % ell == 0 and order % (ell*ell)
    logs = {tuple(map(int, i*generator)): i for i in range(order)}
    fixed_lines.PRIME = prime
    reps = fixed_lines.class_representatives()
    data = [fixed_class(g, prime, s, divisor, triples, small, logs) for g in reps[1:]]
    values = [[v % ell for v in row["logs"]] for row in data]
    u, v, a, b, w = values[0][0], values[0][2], values[1][0], values[2][0], values[3][0]
    assert values == [[u,u,v,v,0], [a,0,0,0,0], [b,0,0,0,0], [w,w,w,0,0]]
    raw = vector(GF(ell), [u,v,a,b,w])
    rows = json.loads((HERE / "detector_rows.json").read_text())
    row = next(row for row in rows if (row["p"], row["ell"]) == (prime, ell))
    assert all(raw.dot_product(vector(GF(ell), relation)) == 0 for relation in row["raw_relations"])
    residue = int(8 * raw.dot_product(vector(GF(ell), row["raw_to_unit_graph"])))
    primary = next(i for i in range(0, order, order//ell) if i % ell == residue)*generator
    if (prime, marking) == (29, 3):
        seed = json.loads((SEED / "frobenius-intersection.json").read_text())
        assert all(row["logs"] == old["logs"] and row["count"] == old["count"] and
                   row["permutation"] == old["permutation"]
                   for row, old in zip(data, seed["fixed_classes"][1:], strict=True))
        assert residue == seed["shadow_log_mod_11"]
    assert primary.order() == (ell if residue else 1)
    return {"p": prime, "ell": ell, "s": marking, "family_to_short_divisor": divisor,
            "short_a4_a6": list(map(int, (small.a4(), small.a6()))), "order": order,
            "generator": list(map(int, generator.xy())), "classes": data,
            "raw_mod_ell": list(map(int, raw)), "shadow_log_mod_ell": residue,
            "primary_shadow": list(map(int, primary.xy())) if not primary.is_zero() else None}


def reciprocal_applications(results):
    # Specialize the actual half-traces: at the split marking prime both
    # signs occur and each is evaluated in the same short coordinates.
    for (p, s), row in results.items():
        assert row["primary_shadow"] == results[p, -s]["primary_shadow"]
    field = GF(23)
    z, u = field(-11), field(7)
    target = EllipticCurve(field, coefficients(z)[1])
    assert z == field(9)**2 and 729/z == field(3)**2
    assert results[23, 9]["primary_shadow"] is None
    x, y = results[23, 3]["primary_shadow"]
    scale = field(-12)/(3*u/z)
    point = target(scale**2*x, scale**3*y)
    assert point.order() == 7

    # R represents d*u^2. The identities hold for every quadratic twist.
    R = PolynomialRing(QQ, "R").fraction_field().gen()
    z = (5*R-729)/(R-5)
    assert (5*z-729)/(z-5) == R and z(-171) == 9
    delta = 9*R/z**2
    a, b = coefficients(z)[1]
    assert coefficients(729/z)[0] == (delta**2*a, delta**3*b)
    at_five = [EllipticCurve(GF(5), ab) for ab in
               [coefficients(GF(5)(9))[1], coefficients(GF(5)(81))[0]]]
    assert all(E.trace_of_frobenius() == -3 for E in at_five)
    torsion_det = QQ(10044)/125
    assert all(GF(ell)(torsion_det) for ell in (7, 11, 37))
    assert results[29, 3]["shadow_log_mod_ell"] and results[31, 9]["shadow_log_mod_ell"]
    return {"176c2_at_23_in_pencil_quotient": [None, list(map(int, point.xy()))],
            "fixed_twist_example": {"d": -19, "u": 3, "modulus": 5*29*31,
                                    "z": 9, "reciprocal_z": 81}}


def main():
    pencil = run_path(str(SEED / "elliptic-factor.py"))
    original, triples = pencil["cubic_identity"]()
    results = {}
    for p, ell, absolute_s, divisor in [(23, 7, 9, 12), (31, 37, 9, 12),
                                        (29, 11, 3, -12), (23, 7, 3, -12)]:
        for s in (absolute_s, -absolute_s):
            pencil["check_smooth"](original, GF(p), GF(p)(6)/(s-1))
            results[p, s] = evaluation(p, ell, s, divisor, triples)
    print(json.dumps({"tests": list(results.values()),
                      "applications": reciprocal_applications(results)}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
