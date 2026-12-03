"""Record the marked residue-field embeddings of the degree-48 field M and the unit residues.

For each split prime q the output gives the torsion basis of E[7] over F_q, its Weil
pairing, and for each of the eight lines of E[7] the generator used, the root of the octic
polynomial of K that the line defines, and the six roots modulo q of the absolute polynomial
of M (recorded in descent_models.json) in the order sigma^0, ..., sigma^5.  At q = 65731
it also gives the residues of the four units of selmer_unit_coordinates.json at these 48
places, the seventh-power residue logarithms, and the projected line logarithms of
prop:unit-kernel, which the program recomputes from the residues with the weights 3^j of
the theta-projection and compares with selmer_unit_basis.json.

Producer of a compact witness: every number can be checked by hand from the models.
"""

import json

from sage.all import EllipticCurve, GF, ZZ, pari, set_random_seed

from selmer_descent_rows import HERE, WEIGHTS, Marking, horner, split_moment


def marking(marked, prime, basis):
    k = GF(prime)
    curve = EllipticCurve(k, [0, -1, 0, -77, 289])
    first, second = [curve(x, y) for x, y in basis]
    pairing, by_line = marked.split_roots(prime, basis)
    octic = marked.octic.defining_polynomial().change_ring(k)
    lines = []
    for i, roots in enumerate(by_line):
        point = first + i*second if i < 7 else second
        lines.append({"line": i, "generator": [int(point[0]), int(point[1])],
                      "places_sigma_0_to_5": [int(r) for r in roots]})
    return pairing, by_line, {
        "q": prime, "torsion_basis_xy": [[int(c) for c in pt] for pt in basis],
        "weil_pairing": int(pairing), "octic_roots": sorted(int(a) for a in octic.roots(multiplicities=False)),
        "lines": lines}


def certificate():
    set_random_seed(0)
    marked = Marking(EllipticCurve([0, -1, 0, -77, 289]))
    fields = json.loads((HERE/"selmer_descent_fields.json").read_text())
    basis_data = json.loads((HERE/"selmer_unit_basis.json").read_text())
    coordinates = json.loads((HERE/"selmer_unit_coordinates.json").read_text())
    models = json.loads((HERE/"descent_models.json").read_text())
    assert [str(c) for c in marked.field.defining_polynomial().list()] == \
        [str(c) for c in models["M_absolute_ascending"]]
    nf = pari.nfinit(pari(marked.field.defining_polynomial()))
    out = {"theta_weights_sigma_0_to_5": list(WEIGHTS), "split_primes": []}
    for case in fields["split_primes"]:
        q = int(case["p"])
        basis = json.loads(case["torsion_basis_xy"]) if isinstance(case["torsion_basis_xy"], str) \
            else case["torsion_basis_xy"]
        pairing, by_line, entry = marking(marked, q, basis)
        assert entry["weil_pairing"] == int(case["pairing"])
        if q == basis_data["split_prime"]:
            logs = {pairing**i: i for i in range(7)}
            units = []
            for vector, row in zip(coordinates, basis_data["units"]):
                value = nf.nfbasistoalg(pari.Col([ZZ(x) for x in vector])).lift()
                element = marked.field(list(reversed(value.Vec().python())))
                residues = [[int(horner(element.list(), r)) for r in line] for line in by_line]
                raw = [[logs[GF(q)(v)**((q-1)//7)] for v in line] for line in residues]
                projected = [sum(x*w for x, w in zip(line, WEIGHTS)) % 7 for line in raw]
                local = split_moment(element, pairing, by_line)
                assert projected == local["line_logs"] == row["line_logs"]
                assert local["moment"] == row["moment"]
                units.append({"residues_by_line": residues, "seventh_power_logs_by_line": raw,
                              "projected_line_logs": projected, "moment": local["moment"]})
            entry["units"] = units
        out["split_primes"].append(entry)
    return out


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=1))
