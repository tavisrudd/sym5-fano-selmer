"""Check the two elliptic models over the rational parameter cover and three specializations."""
import json
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from runpy import run_path

from sage.all import EllipticCurve, GF, PolynomialRing, QQ, pari

from detector_rows import LEGACY, cup_matrix, reduce_equations


def missing_graph_at_59():
    spec = spec_from_file_location("fano_cups", LEGACY / "frobenius-intersection.py")
    cups = module_from_spec(spec)
    spec.loader.exec_module(cups)
    cups.PRIME, cups.FIELD = 59, GF(7)
    actions = list(map(cups.edge_action, cups.GROUP))
    basis = cups.invariant_forms(actions)
    measure = cup_matrix(cups, cups.central_weights(), actions, basis, 59, 7)
    graph = cups.projected_graph()*basis.T
    witness = next(row for row in measure.right_kernel_matrix() if graph.dot_product(row))
    assert (measure*witness).is_zero()
    return {"cup_kernel_vector": list(map(int, witness)), "graph": int(graph.dot_product(witness))}


def main():
    pencil = run_path(str(Path(__file__).resolve().parent / "elliptic-factor.py"))
    root, quotient = pencil["elliptic_models"]()
    cubic, _ = pencil["cubic_identity"]()
    s = root.base_field().gen()
    z = s*s
    cover = (5*z-729)/(z-5)
    delta = 9*cover/z**2
    assert root.a4()(27/s) == delta**2*quotient.a4()
    assert root.a6()(27/s) == delta**3*quotient.a6()
    u = PolynomialRing(QQ, "u").fraction_field().gen()
    parameter = (5*u*u-729)/(u*u-5)
    assert (5*parameter-729)/(parameter-5) == u*u
    assert parameter(27/u) == 729/parameter

    # Both models have coefficients in z. Extract each even coefficient
    # polynomial in s so evaluations stay over the stated ground field.
    def at_z(model, value):
        coeff = []
        for f in (model.a4(), model.a6()):
            poly = f.numerator()
            assert f.denominator() == 1 and all(i % 2 == 0 for i in poly.exponents())
            coeff.append(sum(poly[i]*value**(i//2) for i in poly.exponents()))
        return EllipticCurve(QQ, coeff)

    rows = []
    graph_rows = {}
    for arg, label, ell, primes in [
        (QQ(7), "176c2", 7, [23, 97]),
        (QQ(4), "3776h2", 13, [29, 107]),
        (QQ(9)/5, "6480t1", 13, [29, 181]),
    ]:
        w = parameter(arg)
        reciprocal = 729/w
        C = at_z(quotient, w)
        B = at_z(root, reciprocal)
        factor = 3*arg/w
        assert B.a4() == factor**4*C.a4() and B.a6() == factor**6*C.a6()
        E = C.global_minimal_model()
        assert E.cremona_label() == label and not E.has_cm()
        local = []
        for p in primes:
            k = GF(p)
            square_roots = []
            for value in (w, reciprocal):
                h = k(value).sqrt()
                h = min(int(h), int(-h))
                pencil["check_smooth"](cubic, k, 6/(k(h)-1))
                square_roots.append(h)
            order = int(E.change_ring(k).cardinality())
            assert order % ell == 0 and order % ell**2 and (p-1) % ell
            key = f"{p},{ell}"
            if key not in graph_rows:
                graph_rows[key] = reduce_equations(p, ell)["raw_to_unit_graph"]
            local.append({"prime": p, "marked_s_up_to_sign": square_roots, "order": order})
        analytic = pari.ellinit(list(E.a_invariants())).lfunsympow(5)
        rows.append({"u": str(arg), "z": str(w), "reciprocal_z": str(reciprocal),
                     "curve": label, "a": list(map(int, E.a_invariants())),
                     "symmetric_fifth_conductor": int(analytic.lfunparams()[0]),
                     "root_number": int(analytic[5]), "ell": ell, "local": local})
    print(json.dumps({"examples": rows, "graph_rows": graph_rows,
                      "obstruction_59_mod_7": missing_graph_at_59()}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
