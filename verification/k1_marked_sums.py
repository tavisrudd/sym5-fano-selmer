"""Raw star logs of one marked Fano surface of the 176c2 reciprocal pair at a good prime.

Usage: sage -python k1_marked_sums.py P SOURCE MARKING [--enumerator batched|k1] [--chords]
       [--cross-check] [--workers N]
  SOURCE is z (the pencil at z=-11) or w (the reciprocal pencil at w=729/z);
  MARKING is an integer s with s^2 equal to that parameter modulo P.
  --enumerator: original batched_lines (O(p^4) pair test, default) or k1_lines (O(p^3)).
  --chords: also recompute every star coordinate with the original second-verifier chord
            formula, summed over all geometric fixed lines (no Frobenius orbits), and
            assert agreement with the orbit-by-orbit incidence sums.

Reuses the original fixed-class evaluator (via k1_fixed_class, a copy with one
performance change) (orbit-by-orbit conic incidences, fixed-locus
count assertion, Frobenius compatibility, transverse chord check) and the original line
descent unchanged; only the prime, the parameter, the marking and optionally the line
enumerator are new.  The root model is used directly (divisor 1).  Prints canonical
JSON on stdout.
"""
import argparse
import json
import multiprocessing
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ORIG = HERE
sys.path.insert(0, str(ORIG))
sys.path.insert(0, str(HERE))

from sage.all import EllipticCurve, GF, matrix  # noqa: E402

import k1_lines  # noqa: E402
from rational_pair_97 import batched_lines  # noqa: E402
from rational_pair_chords import edge_value  # noqa: E402
from twist_fixed_lines import (SEED, coefficients, cubic_coefficients, descended_basis,  # noqa: E402
                               edge_forms, fixed_lines, quotient_chart, run_path)
from k1_fixed_class import fixed_class  # noqa: E402


def parameter(p, source):
    z = GF(p)(-11)
    return z if source == "z" else 729/z


def chord_check(p, s, triples, root, generator, data, indices, enumerate_lines):
    """Independent evaluator for one class: original second-verifier chords over every
    geometric fixed line, compared with the orbit-by-orbit star logs."""
    t = 6/(s-1)
    chart = quotient_chart(s, 1)
    g = tuple(data["permutation"])
    _, basis = descended_basis(g, p)
    field = basis.base_ring()
    curve = root.change_ring(field)
    forms = {}
    for h in reversed(fixed_lines.GROUP):
        i, j = h[4:]
        if i < j:
            forms[i, j] = matrix(field, [edge_forms([r[k] for k in h], t) for r in basis])
    totals = [curve(0) for _ in indices]
    count = 0
    for entry in enumerate_lines(cubic_coefficients(basis, t, triples)):
        count += 1
        line = matrix(field, 2, 5, entry)
        for h, i in enumerate(indices):
            totals[h] += edge_value(line, forms, i, 5, curve, chart)
    assert count == data["count"]
    for i, point in zip(indices, totals):
        assert point == curve(data["logs"][i]*generator)
    return len(indices)


CONTEXT = {}
STAR_INDICES = [(0, 2), (0,), (0,), (0,)]


def one_class(index):
    c = CONTEXT
    g = fixed_lines.class_representatives()[1:][index]
    data = fixed_class(g, c["p"], c["s"], 1, c["triples"], c["root"], c["logs"],
                       c["enumerate_lines"])
    if c["cross_check"]:
        # Both enumerators must return the same set of reduced echelon bases.
        _, basis = descended_basis(g, c["p"])
        coeffs = cubic_coefficients(basis, 6/(c["s"]-1), c["triples"])
        assert set(batched_lines(coeffs)) == set(k1_lines.rational_lines(coeffs, c["p"]))
    checked = 0
    if c["chords"]:
        checked = chord_check(c["p"], c["s"], c["triples"], c["root"], c["generator"], data,
                              STAR_INDICES[index], c["enumerate_lines"])
    return data, checked


def marked_sums(p, source, marking, enumerator="batched", chords=False, workers=4,
                cross_check=False):
    k = GF(p)
    s = k(marking)
    value = parameter(p, source)
    assert s*s == value
    root = EllipticCurve(k, coefficients(value)[0])
    order = int(root.cardinality())
    assert order % 7 == 0 and order % 49
    generators = [P for P in root.points() if P.order() == order]
    assert generators, "root group must be cyclic"
    generator = min(generators, key=lambda P: tuple(map(int, P.xy())))
    logs = {tuple(map(int, i*generator)): i for i in range(order)}
    fixed_lines.PRIME = p
    pencil = run_path(str(SEED / "elliptic-factor.py"))
    original, triples = pencil["cubic_identity"]()
    pencil["check_smooth"](original, k, 6/(s-1))
    if enumerator == "batched":
        enumerate_lines = batched_lines
    else:
        def enumerate_lines(coeffs):
            return k1_lines.rational_lines(coeffs, p)
    CONTEXT.update(p=p, s=s, triples=triples, root=root, logs=logs, generator=generator,
                   enumerate_lines=enumerate_lines, chords=chords,
                   cross_check=cross_check)
    # The four classes are independent; fork workers inherit CONTEXT.
    with multiprocessing.get_context("fork").Pool(workers) as pool:
        results = pool.map(one_class, range(4), chunksize=1)
    classes = [data for data, _ in results]
    out = {"p": p, "source": source, "parameter": int(value), "s": int(marking),
           "enumerator": enumerator, "root_a4_a6": [int(root.a4()), int(root.a6())],
           "order": order, "generator": list(map(int, generator.xy())), "classes": classes}
    if chords:
        out["chord_coordinates_checked"] = sum(checked for _, checked in results)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("p", type=int)
    parser.add_argument("source", choices=("z", "w"))
    parser.add_argument("marking", type=int)
    parser.add_argument("--enumerator", choices=("batched", "k1"), default="batched")
    parser.add_argument("--chords", action="store_true")
    parser.add_argument("--cross-check", action="store_true",
                        help="assert batched_lines and k1_lines agree (output unaffected)")
    parser.add_argument("--workers", type=int, default=4, help="processes (output unaffected)")
    args = parser.parse_args()
    print(json.dumps(marked_sums(args.p, args.source, args.marking, args.enumerator,
                                 args.chords, args.workers, args.cross_check), indent=2, sort_keys=True))
