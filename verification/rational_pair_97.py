"""Test the rational half-trace on the 176c2 pencil quotient at 97 modulo 7."""
import json
from itertools import combinations

from sage.all import EllipticCurve, GF, PolynomialRing, QQ, vector

from detector_rows import reduce_equations
from twist_fixed_lines import HERE, SEED, coefficients, fixed_class, fixed_lines, run_path


def batched_lines(coefficients):
    """Impose both tangent-plane equations on bounded batches of echelon bases."""
    for i, j in combinations(range(5), 2):
        first, second = [0]*5, [0]*5
        first[i], second[j] = 1, 1
        free = [h for h in range(i+1, 5) if h != j]
        a, da = fixed_lines.cubic_zeros(fixed_lines.chart_points(first, free), coefficients)
        b, db = fixed_lines.cubic_zeros(
            fixed_lines.chart_points(second, list(range(j+1, 5))), coefficients)
        for start in range(0, len(a), 64):
            block = a[start:start+64]
            zeros = ((da[start:start+64] @ b.T) % fixed_lines.PRIME == 0)
            zeros &= ((block @ db.T) % fixed_lines.PRIME == 0)
            for r, t in zip(*zeros.nonzero()):
                yield tuple(block[r].tolist()+b[t].tolist())


def marked_sums(marking):
    k = GF(97)
    s = k(marking)
    z = s*s
    assert z == k(-11)
    root = EllipticCurve(k, coefficients(z)[0])
    order = int(root.cardinality())
    assert order == 105
    generator = min((P for P in root.points() if P.order() == order),
                    key=lambda P: tuple(map(int, P.xy())))
    logs = {tuple(map(int, i*generator)): i for i in range(order)}
    fixed_lines.PRIME = 97
    pencil = run_path(str(SEED / "elliptic-factor.py"))
    original, triples = pencil["cubic_identity"]()
    pencil["check_smooth"](original, k, 6/(s-1))
    classes = [fixed_class(g, 97, s, 1, triples, root, logs, batched_lines)
               for g in fixed_lines.class_representatives()[1:]]
    return {"s": marking, "generator": list(map(int, generator.xy())), "classes": classes}


def certificate(markings):
    k, residues = GF(97), GF(7)
    z = k(-11)
    root_ab, quotient_ab = coefficients(z)
    root, quotient = EllipticCurve(k, root_ab), EllipticCurve(k, quotient_ab)
    assert quotient.cardinality() == root.cardinality() == 105
    var = PolynomialRing(k, "x").gen()
    phi = root.isogeny(var-3*(z-5)*(z+27))
    assert phi.degree() == 3 and phi.codomain() == quotient
    row = reduce_equations(97, 7)
    earlier = json.loads((HERE / "reciprocal_pair.json").read_text())
    assert row["raw_to_unit_graph"] == earlier["graph_rows"]["97,7"]
    assert {m["s"] for m in markings} == {38, -38} and len(markings) == 2
    images = []
    for result in markings:
        values = [[x % 7 for x in data["logs"]] for data in result["classes"]]
        u, v = values[0][0], values[0][2]
        a, b, w = [values[i][0] for i in (1, 2, 3)]
        assert values == [[u,u,v,v,0], [a,0,0,0,0], [b,0,0,0,0], [w,w,w,0,0]]
        raw = vector(residues, [u,v,a,b,w])
        assert all(raw.dot_product(vector(residues, rel)) == 0 for rel in row["raw_relations"])
        log = int(8*raw.dot_product(vector(residues, row["raw_to_unit_graph"])))
        exponent = next(i for i in range(0, 105, 15) if i % 7 == log)
        point = exponent*root(*result["generator"])
        image = 9*phi(point)
        assert point.order() == image.order() == (7 if log else 1)
        result.update(raw_mod_7=list(map(int, raw)), root_log_mod_7=log,
                      root_point=coordinates(point), quotient_point=coordinates(image))
        images.append(image)
    half_trace = 4*sum(images, quotient(0))  # 4 is the inverse of 2 on 7-torsion.
    assert 2*half_trace == images[0]+images[1]

    target = EllipticCurve(QQ, coefficients(QQ(-11))[1])
    minimal = target.global_minimal_model()
    assert minimal.cremona_label() == "176c2" and not minimal.has_cm()
    assert minimal.ap(5) == -3 and residues(QQ(10044)/125) == 1
    at_23 = json.loads((HERE / "twist_fixed_lines.json").read_text())["applications"]
    zero, nonzero = at_23["176c2_at_23_in_pencil_quotient"]
    small_23 = EllipticCurve(GF(23), coefficients(GF(23)(-11))[1])
    assert zero is None and small_23(*nonzero).order() == 7
    assert target.isomorphism_to(minimal).tuple() == (24, -192, 0, 0)
    minimal_rows = []
    for p, point in [(23, small_23(*nonzero)), (97, half_trace)]:
        local = minimal.change_ring(GF(p))
        image = local(0)
        if not point.is_zero():
            x, y = point.xy()
            image = local((x+192)/24**2, y/24**3)
        generator = min((P for P in local.points() if P.order() == 7),
                        key=lambda P: tuple(map(int, P.xy())))
        log = next(i for i in range(7) if i*generator == image)
        minimal_rows.append({"p": p, "column": "B" if p == 23 else "A",
                             "point": coordinates(image), "generator": coordinates(generator),
                             "log_mod_7": log})
    determinant = -minimal_rows[0]["log_mod_7"]*minimal_rows[1]["log_mod_7"] % 7
    return {"p": 97, "ell": 7, "quotient": list(map(int, quotient_ab)),
            "minimal_model": list(map(int, minimal.a_invariants())),
            "graph_coefficients": row["raw_to_unit_graph"], "graph_cup_rank": row["cup_rank"],
            "markings": markings, "first_half_trace": coordinates(half_trace),
            "row_at_23": [zero, nonzero], "minimal_model_nonzero_entries": minimal_rows,
            "determinant_mod_7": determinant}


def coordinates(point):
    return None if point.is_zero() else list(map(int, point.xy()))


if __name__ == "__main__":
    print(json.dumps(certificate([marked_sums(s) for s in (38, -38)]), indent=2, sort_keys=True))
