"""The marking character and the twist obstructions on two specified isogeny orbits."""
import json
from pathlib import Path
from runpy import run_path

from sage.all import EllipticCurve, GF, NumberField, PolynomialRing, QQ, matrix


LEGACY = Path(__file__).resolve().parent


def moved(line, permutation):
    return line.matrix_from_columns([permutation.index(i) for i in range(6)])


def edge_image(s, line, curve):
    """Evaluate the oriented conic edge on a line transverse to this chart."""
    field = s.parent()
    v = PolynomialRing(field, "v").gen()
    t = 6 / (s-1)
    m = t**2 + 3*t + 9
    a, b = (-3*v-t-3)/m, ((t+3)*v+t)/m
    f = -t*(a**3+a*a*b-2*a*b*b-b**3) + 3*a*b*(a+b) - (3*a-t*b)*v/t**2
    assert f.degree() == 3 and f[0] and f.discriminant()
    rows = []
    for coords in line:
        a = (coords[0]+coords[1])/2
        b = (coords[2]+coords[3])/2
        rows.append([t*a+(t+3)*b, -(t+3)*a-3*b, t*(coords[0]-coords[1])/2,
                     (coords[2]-coords[3])/2, (coords[4]-coords[5])/2])
    forms = matrix(field, rows)
    forms = forms[:, :2].inverse()*forms
    q, y, w = [v*forms[0, i]+forms[1, i] for i in (2, 3, 4)]
    intersection = q*q-v
    assert intersection.degree() == 2
    chord = (w+q*y) % intersection
    assert (chord**2-f) % intersection == 0
    third = (chord[1]**2-f[2])/f[3] + intersection[1]/intersection[2]
    scale = 18*(s*s+3)/(s-1)
    return curve(scale**2*(f[3]*third+f[2]/3), -scale**3*f[3]*chord(third))


def marking(root):
    s = root.base_field().gen()
    group = run_path(str(LEGACY / "fano-shadow.py"))["marked_permutations"]()
    gamma = (3, 2, 0, 1, 4, 5)
    square = tuple(gamma[i] for i in gamma)
    assert gamma not in group and square in group
    assert all(tuple(gamma[h[gamma.index(i)]] for i in range(6)) in group for h in group)
    triple_orbit = {frozenset(h[:3]) for h in group}
    assert len(triple_orbit) == 10
    assert all(frozenset(gamma[i] for i in triple) not in triple_orbit for triple in triple_orbit)
    base = matrix(QQ, [(0, 0, 1, -1, 0, 0), (0, 0, 0, 0, 1, -1)])
    plus, minus = [], []
    for g in [(0, 2, 1, 4, 3, 5), (0, 3, 1, 5, 2, 4)]:
        assert g in group
        line = moved(base, g)
        plus.append(edge_image(s, line, root))
        minus.append(edge_image(-s, moved(line, gamma), root))
    diff = plus[0]-plus[1]
    assert not (2*diff).is_zero() and minus[0]-minus[1] == -diff
    charts = []
    test_line = moved(base, (0, 2, 1, 4, 3, 5))
    for field, value in [(QQ, 3), (QQ, 9), (GF(23), 9), (GF(31), 9)]:
        point = field(value)
        model = EllipticCurve(field, [field(root.a4()(value)), field(root.a6()(value))])
        assert model.discriminant()
        assert not edge_image(point, test_line.change_ring(field), model).is_zero()
        charts.append([int(field.characteristic()), value])
    return {"permutation": gamma, "edge_sign": -1, "determinant_sign": -1,
            "projected_sign": 1,
            "nonempty_incidence_charts_char_and_s": charts,
            "y_on_test_lines_at_s_9": [[int(P[1](9)) for P in row] for row in (plus, minus)]}


def fibres(curve):
    """Take the twist norm in each irreducible z-orbit before adjoining any square roots."""
    field = curve.base_field()
    z = PolynomialRing(field, "z").gen()
    d = z-5
    models = [
        ("root", (z+27)*(z+3)**3, z, -27*d*d*(z+3)*(z+27),
         54*d**3*(z+27)*(z*z+18*z-27)),
        ("quotient", (z+27)*(z+243)**3, z**3, -27*d*d*(z+27)*(z+243),
         54*d**3*(z+27)*(z*z-486*z-19683)),
    ]
    result = {}
    for name, numerator, denominator, a, b in models:
        result[name] = []
        for h, multiplicity in (numerator-curve.j_invariant()*denominator).factor():
            assert multiplicity == 1 and h.is_monic()
            # In the residue field delta is b*A/(a*B); check both twist identities.
            top = b*curve.a4()
            bottom = a*curve.a6()
            assert (a*bottom**2 - curve.a4()*top**2) % h == 0
            assert (b*bottom**3 - curve.a6()*top**3) % h == 0
            norm = h.resultant(top) / h.resultant(bottom)
            rational_norm = norm if field is QQ else norm.norm()
            row = {"degree_over_base": int(h.degree()),
                   "rational_norm_square_class": int(rational_norm.squarefree_part())}
            if field is QQ and h.degree() == 1:
                row["z"] = int(-h[0])
            result[name].append(row)
    return result


def main():
    root, _ = run_path(str(LEGACY / "elliptic-factor.py"))["elliptic_models"]()
    target = EllipticCurve(QQ, [-68229, 6852141])
    division = target.division_polynomial(2).monic()
    assert division.is_irreducible() and division.discriminant().is_square()
    field = NumberField(division, "u")
    rows = {}
    for curve in target.isogeny_class():
        direct = fibres(curve)
        for orbit in direct.values():
            assert [row["degree_over_base"] for row in orbit] == [1, 3]
            assert [row.get("z") for row in orbit if row["rational_norm_square_class"] == 1] in ([], [81])
        kernels = [h for h, _ in curve.division_polynomial(2).change_ring(field).factor()]
        assert len(kernels) == 3 and all(h.degree() == 1 for h in kernels)
        # The three kernels are conjugate in the cyclic cubic division field.
        neighbour = curve.change_ring(field).isogeny(kernels[0]).codomain()
        layer_two = fibres(neighbour)
        for orbit in layer_two.values():
            assert [row["degree_over_base"] for row in orbit] == [1, 3]
            assert all(row["rational_norm_square_class"] != 1 for row in orbit)
        rows[str(curve.j_invariant())] = {"direct": direct, "degree_two_neighbour": layer_two}
    assert set(rows) == {"6912", "790272"}
    print(json.dumps({"marking": marking(root), "orbits": rows}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
