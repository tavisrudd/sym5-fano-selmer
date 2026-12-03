"""Reduce the existing fixed-line equations to a linear form on conjugacy-class data."""
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys

import numpy as np
from sage.all import GF, block_diagonal_matrix, identity_matrix, matrix, vector


LEGACY = Path(__file__).resolve().parent
sys.path.insert(0, str(LEGACY))


def cup_matrix(cups, weights, actions, invariants, prime, ell):
    operators = []
    for action in actions:
        right = block_diagonal_matrix(action, GF(ell)(prime)*action)
        operators.append(np.array([[cups.second_minor(right, i, j) for j in cups.PAIRS]
                                   for i in cups.PAIRS], dtype="int64"))
    inverse = cups.inverse_pairing()
    tables = cups.cup_indices()
    basis = np.array(invariants.T, dtype="int64")
    rows = []
    for coefficients in np.array(weights, dtype="int64"):
        op = sum(a*b for a, b in zip(coefficients, operators)) % ell
        diagonal = (inverse @ op.T) % ell
        for table in tables:
            i, j, coordinate, sign = table.T
            values = np.zeros(100, dtype="int64")
            np.add.at(values, coordinate, diagonal[i, j]*sign)
            rows.append(list((values @ basis) % ell))
    return matrix(GF(ell), rows)


def class_columns(cups, weights, reps, field):
    columns, keys = [], []
    for index, g in enumerate(reps):
        centralizer = [h for h in cups.GROUP if cups.conjugate(h, g) == g]
        relations = matrix(field, [row for h in centralizer for row in
                           (cups.edge_action(h).T-identity_matrix(field, 5)).rows()])
        for direction in relations.right_kernel_matrix():
            raw = {h: vector(field, 5) for h in cups.GROUP}
            values = list(direction)+[0]
            for h in cups.GROUP:
                a = cups.inverse(h)
                raw[cups.conjugate(h, g)] = [values[a[i]]-values[a[5]] for i in range(5)]
            columns.append((weights*matrix(field, [raw[h] for h in cups.GROUP])).list())
            keys.append([index, list(map(int, direction))])
    return matrix(field, columns).T, keys


def reduce_equations(prime, ell):
    spec = spec_from_file_location("fano_cups", LEGACY / "frobenius-intersection.py")
    cups = module_from_spec(spec)
    spec.loader.exec_module(cups)
    field = GF(ell)
    cups.FIELD, cups.PRIME = field, prime
    actions = list(map(cups.edge_action, cups.GROUP))
    invariants = cups.invariant_forms(actions)
    weights = cups.central_weights()
    measure = cup_matrix(cups, weights, actions, invariants, prime, ell)
    graph = cups.projected_graph()*invariants.T
    raw, keys = class_columns(cups, weights, cups.class_representatives(), field)

    # Solve simultaneously for the three cup coordinates and five raw traces.
    # A formula is valid precisely when it agrees on this full solution space.
    allowed = measure.augment(-raw).right_kernel_matrix()
    raw_domain = allowed[:, 3:]
    desired = allowed[:, :3]*graph
    coefficients = raw_domain.solve_right(desired)
    assert raw_domain*coefficients == desired
    constraints = raw_domain.right_kernel_matrix()
    assert raw_domain*constraints.T == 0
    assert measure.right_kernel().is_subspace(matrix(field, [graph]).right_kernel())
    assert keys == [[1,[1,1,0,0,0]], [1,[0,0,1,1,0]], [2,[1,0,0,0,0]],
                    [3,[1,0,0,0,0]], [4,[1,1,1,0,0]]]
    out = {"p": prime, "ell": ell, "cup_rank": int(measure.rank()),
           "raw_to_unit_graph": list(map(int, coefficients)),
           "raw_relations": [list(map(int, row)) for row in constraints],
           "fixed_symmetric_power_indices":
               [i for i in range(6) if field(prime)**(i-2) == 1]}
    if (prime, ell) == (29, 11):
        data = json.loads((LEGACY / "frobenius-intersection.json").read_text())
        logs = [row["logs"] for row in data["fixed_classes"]]
        actual = vector(field, [logs[1][0], logs[1][2], logs[2][0], logs[3][0], logs[4][0]])
        assert measure*measure.solve_right(raw*actual) == raw*actual
        # Restore the fourfold cup scale and the surface-minus-inverse factor.
        residue = int(8*coefficients.dot_product(actual))
        assert residue == data["shadow_log_mod_11"] == 6
        out["control_log"] = residue
    return out


if __name__ == "__main__":
    print(json.dumps([reduce_equations(p, ell) for p, ell in [(29,11), (23,7), (31,37)]],
                     indent=2, sort_keys=True))
