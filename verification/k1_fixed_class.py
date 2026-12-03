"""original twist_fixed_lines.fixed_class with one change: orbit keys come from a single sort.

The body below is copied from twist_fixed_lines.py (fixed_class, lines 129-201,
pinned in SHA256SUMS) and differs only in the marked loop header.  the original version calls
min() over the remaining set once per Frobenius orbit, which is quadratic in the number of
fixed lines and dominates at p=653 (about 4*10^5 lines per class).  Visiting keys in
sorted order yields the same sequence of keys, hence identical output; k1_marked_sums.py
uses this copy and the 23 and 97 outputs are byte-identical to runs with the original.
"""
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

from sage.all import EllipticCurve, GF, matrix  # noqa: E402

from twist_fixed_lines import (coefficients, cubic_coefficients, descended_basis,  # noqa: E402
                               edge_coordinates, edge_forms, edge_image, fixed_lines,
                               quotient_chart)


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
    # K1 change: visit orbit keys in increasing order from one sort instead of calling
    # min(lines) once per orbit (quadratic in the number of lines).  The keys, and so
    # every output field, are the same as in the original function.
    order = sorted(lines)
    position = 0
    while lines:
        while order[position] not in lines:
            position += 1
        key = order[position]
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
