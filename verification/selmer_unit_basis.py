"""Verify four global units and the two necessary Selmer equations on their span."""

import json

from sage.all import EllipticCurve, GF, Matrix, ZZ, pari, set_random_seed

from selmer_descent_rows import HERE, WEIGHTS, Marking, OrdinaryRow, horner, split_moment


def certificate():
    set_random_seed(0)
    marked = Marking(EllipticCurve([0, -1, 0, -77, 289]))
    ordinary = OrdinaryRow(marked)
    field = marked.field
    polynomial = pari(field.defining_polynomial())
    split_data = json.loads((HERE / "selmer_descent_fields.json").read_text())
    case, = [entry for entry in split_data["split_primes"] if entry["p"] == 65731]
    split = marked.split_roots(case["p"], case["torsion_basis_xy"])
    pairing, roots_by_line = split
    logarithms = {pairing**i: i for i in range(7)}
    coordinates = json.loads((HERE / "selmer_unit_coordinates.json").read_text())
    roots = [pari.Mod(pari(z.polynomial()), polynomial) for z in marked.conjugates]
    rows = []
    for vector in coordinates:
        assert len(vector) == field.degree()
        value = ordinary.nf.nfbasistoalg(pari.Col([ZZ(x) for x in vector])).lift()
        assert ordinary.nf.nfeltnorm(value) == 1
        conjugates = [value.subst(polynomial.variable(), root) for root in roots]
        assert conjugates[0] * conjugates[3] == 1
        assert conjugates[0] * conjugates[2] * conjugates[4] == 1
        element = field(list(reversed(value.Vec().python())))
        local = split_moment(element, *split)
        inverse_logs = []
        for line in roots_by_line:
            raw = [logarithms[horner(element.list(), r)**((case["p"]-1)//7)] for r in line]
            inverse_logs.append(sum(WEIGHTS[-j % 6]*x for j, x in enumerate(raw)) % 7)
        rows.append({"ordinary": ordinary.evaluate(element), **local,
                     "inverse_character_line_logs": inverse_logs})
    lines = Matrix(GF(7), [r["line_logs"] for r in rows])
    equations = Matrix(GF(7), [[r["ordinary"], *r["moment"]] for r in rows])
    inverse = Matrix(GF(7), [r["inverse_character_line_logs"] for r in rows])
    inverse_columns = inverse.pivots()
    assert len(inverse_columns) == 4
    columns = lines.pivots()
    assert len(columns) == 4 and equations.rank() == 2
    minor = equations.matrix_from_rows_and_columns([0, 1], [0, 2]).det()
    assert minor != 0
    return {"split_prime": case["p"], "units": rows,
            "independent_line_indices": list(map(int, columns)),
            "line_minor": int(lines.matrix_from_columns(columns).det()),
            "inverse_character_indices": list(map(int, inverse_columns)),
            "inverse_character_minor": int(inverse.matrix_from_columns(inverse_columns).det()),
            "ordinary_and_second_moment_minor": int(minor),
            "kernel_dimension_on_units": int(equations.left_kernel().dimension())}


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
