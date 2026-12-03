"""Check the two seed reductions, the fixed-field parameter curve and the three-source cover."""
import json
from itertools import combinations
from pathlib import Path
from runpy import run_path

from sage.all import EllipticCurve, GF, NumberField, PolynomialRing, QQ, ZZ, matrix

from source_orbits import edge_image, moved


def coefficients(z):
    d = z-5
    root = (-27*d**2*(z+3)*(z+27), 54*d**3*(z+27)*(z*z+18*z-27))
    quotient = (-27*d**2*(z+27)*(z+243), 54*d**3*(z+27)*(z*z-486*z-19683))
    return root, quotient


def twist(z):
    return (5*z-729)/(z-5)


def oriented_seed(k, seed_dir):
    # Add the two seed incidences directly over the splitting field and compare
    # with the relative chord, which uses a different Weierstrass ordinate.
    seed = run_path(str(seed_dir / "fixed_lines.py"))
    extension = GF(29**2, name="v")
    root = EllipticCurve(k, [-9, 9])
    family_root, family_quotient = [EllipticCurve(k, ab) for ab in coefficients(k(9))]
    scale = k(-12)

    def transport(point, model):
        x, y = point.xy()
        return model(scale**2 * k(x), scale**3 * k(y))

    base = matrix(k, [(0, 0, 1, -1, 0, 0), (0, 0, 0, 0, 1, -1)])
    witnesses = []
    for permutation in [(0, 2, 1, 4, 3, 5), (0, 3, 1, 5, 2, 4)]:
        line = moved(base, permutation)
        chart = matrix(k, [seed["unmark"](row) for row in line])
        chart = chart[:, :2].inverse() * chart
        point = seed["INCIDENCE"]["direct_incidence"](
            chart.row(0)[2:], chart.row(1)[2:], extension, root.change_ring(extension))
        image = edge_image(k(3), line, family_root)
        assert image == transport(point, family_root) and image != -image
        witnesses.append([list(map(int, point.xy())), list(map(int, image.xy()))])

    certificate = json.loads((seed_dir / "frobenius-intersection.json").read_text())
    local_root = transport(root(*certificate["root_shadow_xy"]), family_root)
    quotient = EllipticCurve(k, [-189, -999])
    local_quotient = transport(quotient(*certificate["velu_shadow_xy"]), family_quotient)
    x = PolynomialRing(k, "x").gen()
    isogeny = family_root.isogeny(x - 3*(k(9)-5)*(k(9)+27))
    assert isogeny.codomain() == family_quotient and 9*isogeny(local_root) == local_quotient
    return {"seed_to_family_scale": -12, "edge_witnesses_seed_family": witnesses,
            "root_shadow_family_xy": list(map(int, local_root.xy())),
            "quotient_shadow_family_xy": list(map(int, local_quotient.xy()))}


def fixed_field():
    x = PolynomialRing(QQ, "x").gen()
    K = NumberField(x*x-181, "a")
    a = K.gen()
    s = (-17+a)/2
    other = (-17-a)/2
    assert s*other == 27 and s+other == -17
    z, w = s*s, other*other
    b, c = coefficients(w)[0], coefficients(z)[1]
    delta = 9*twist(z)/z**2
    assert b == (delta**2*c[0], delta**3*c[1])
    assert twist(z) == (16*a+187)**2/421
    assert not K(421).is_square()

    # The same identity holds along the parameter curve. With d^2=n^2-108,
    # z=(n+d)^2/4 and 5n^2-1024=421h^2, it provides the square root over L.
    R = PolynomialRing(QQ, names=("n", "d"))
    n, d = R.gens()
    Z = (n+d)**2/4
    identity = (5*Z-729)*(5*n*n-1024) - (Z-5)*(16*d-11*n)**2
    assert identity.reduce([d*d-n*n+108]) == 0

    source = Path(__file__).resolve().parent / "elliptic-factor.py"
    pencil = run_path(str(source))
    marked, _ = pencil["cubic_identity"]()
    k = GF(29)
    seed = k(3)
    pencil["check_smooth"](marked, k, 6/(seed-1))
    orientation = oriented_seed(k, source.parent)
    reductions = []
    for p in (5, 29):
        field = GF(p)
        residues = sorted(int(i) for i in field if i*i+17*i+27 == 0)
        assert residues == ([1, 2] if p == 5 else [3, 9])
        # A separate degree-one place is chosen for each conjugate source.
        seed_z = field(9)
        models = [EllipticCurve(field, ab) for ab in coefficients(seed_z)]
        assert all(E.trace_of_frobenius() == -3 for E in models)
        for E, short in zip(models, [(-9, 9), (-189, -999)]):
            assert E.a4() == field(12)**4*short[0] and E.a6() == field(12)**6*short[1]
        reductions.append({"p": p, "s_residues": residues, "seed_trace": -3,
                           "square_421": bool(field(421).is_square())})
    return {"s_trace": -17, "s_norm": 27, "K_radicand": 181, "second_radicand": 421,
            "z": str(z), "local": reductions, "at_29": orientation}


def parameter_curve():
    B = ZZ(181*421)
    A = 5*B
    e, f = 108*A, 1024*B
    E = EllipticCurve(QQ, [0, -e-f, 0, e*f, 0])
    P = E(A*289, -17*A*B)
    assert (2*P)[0] == QQ(94256982169)/1156 and (2*P)[0].denominator() % 17 == 0
    # Odd multiples have the same three square classes as P. The ninth
    # gives a second rational parameter satisfying the two local conditions.
    Q = 9*P
    n = -(Q[0]/A).sqrt()
    v = ((n*n-108)/181).sqrt()
    h = ((5*n*n-1024)/421).sqrt()
    assert n.parent() is QQ and v in QQ and h in QQ
    assert 181*v*v == n*n-108 and 421*h*h == 5*n*n-1024
    assert GF(29)(n) == 12 and GF(5)(n)**2 == 4
    return {"A": int(A), "point": list(map(int, P.xy())), "doubled_x": str((2*P)[0]),
            "ninth_multiple_parameter": str(n)}


def branch_support(f):
    top, bottom = f.numerator(), f.denominator()
    assert (top.degree()-bottom.degree()) % 2 == 0
    return {poly.monic() for part in (top, bottom) for poly, exponent in part.factor()
            if exponent % 2}


def three_source_genera():
    r = PolynomialRing(QQ, "r").fraction_field().gen()
    z = 27*(r**3-1)
    v = 27*(((r+2)/(r-1))**3-1)
    a, b = coefficients(z)[1]
    c, d = coefficients(v)[1]
    mismatch = d*a/(c*b)
    assert mismatch**2*a == c and mismatch**3*b == d
    classes = [r.parent().one(), twist(z), mismatch, mismatch*twist(v)]
    rows = []
    for size in (3, 4):
        for subset in combinations(range(4), size):
            supports = [branch_support(classes[i]/classes[subset[0]]) for i in subset[1:]]
            support = set().union(*supports)
            rank = int(matrix(GF(2), [[int(f in s) for f in support] for s in supports]).rank())
            assert rank == size-1
            ramified = int(sum(f.degree() for f in support))
            genus = 1+2**(rank-2)*(ramified-4)
            rows.append({"subset": subset, "branch_points": ramified,
                         "square_class_rank": rank, "genus": genus})
    z = PolynomialRing(QQ, "z").gen()
    unique = {}
    for label in ["176c2", "3776h2", "6480t1"]:
        j = EllipticCurve(label).j_invariant()
        factors = list(((z+27)*(z+243)**3-j*z**3).factor())
        assert [(f.degree(), m) for f, m in factors] == [(1, 1), (3, 1)]
        unique[label] = str(-factors[0][0][0])
    return {"covers": rows, "sole_rational_quotient_parameter": unique}


if __name__ == "__main__":
    print(json.dumps({"example": fixed_field(), "parameter_curve": parameter_curve(),
                      "alignment_genera": three_source_genera()}, indent=2, sort_keys=True))
