"""Check each weighted coordinate by summing chords over all geometric fixed lines."""
import json
from itertools import permutations

from sage.all import EllipticCurve, GF, matrix

from rational_pair_97 import batched_lines
from twist_fixed_lines import (HERE, SEED, coefficients, cubic_coefficients, descended_basis,
                              edge_forms, fixed_lines, quotient_chart, run_path)


def chord(rows, curve, chart):
    """Add the two conic images using the chord over the line's field of definition."""
    (v,w,q,y,h), (V,W,Q,Y,H) = rows
    ax, bx, ay = chart
    det = v*W-V*w
    if det:
        a, b = (q*W-Q*w)/det, (v*Q-V*q)/det
        c, d = (y*W-Y*w)/det, (v*Y-V*y)/det
        e, f = (h*W-H*w)/det, (v*H-V*h)/det
        if not a:
            xi = b*b
            return curve(ax*xi+bx, ay*(e*xi+f+b*(c*xi+d)))
        # Reduce the ordinate h+q*y to m*xi+n modulo (a*xi+b)^2-xi.
        m, n = e+a*d+c*(1/a-b), f+b*d-c*b*b/a
        slope = ay*m/ax
        x = slope*slope-2*bx+ax*(2*a*b-1)/(a*a)
        return curve(x, -slope*(x-bx)-ay*n)
    det = q*W-Q*w
    if det:
        xi = (q*V-Q*v)/det
        c, f = (y*W-Y*w)/det, (q*H-Q*h)/det
        mean = f+c*xi
        return 2*curve(ax*xi+bx, ay*mean) if mean else curve(0)
    if v*Q-V*q:
        return curve(0)
    return None


def edge_value(line, forms, i, j, curve, chart):
    def oriented(a, b):
        point = chord((line*forms[min(a,b), max(a,b)]).rows(), curve, chart)
        return point if point is None or a < b else -point

    point = oriented(i, j)
    if point is not None:
        return point
    # Recover a missing edge along any simple path of available edges.
    others = sorted(set(range(6))-{i,j})
    for length in range(1, len(others)+1):
        for internal in permutations(others, length):
            path = (i,)+internal+(j,)
            edges = [oriented(a, b) for a, b in zip(path, path[1:])]
            if all(P is not None for P in edges):
                return sum(edges, curve(0))
    raise ValueError("Incidence edges do not connect the marked vertices")


def verify_marking(result, triples):
    k = GF(97)
    s = k(result["s"])
    t = 6/(s-1)
    small = EllipticCurve(k, coefficients(s*s)[0])
    generator = small(*result["generator"])
    chart = quotient_chart(s, 1)
    fixed_lines.PRIME = 97
    for data, indices in zip(result["classes"], [(0,2), (0,), (0,), (0,)], strict=True):
        g = tuple(data["permutation"])
        _, basis = descended_basis(g, 97)
        field = basis.base_ring()
        curve = small.change_ring(field)
        forms = {}
        # Choose the other marking of each unordered edge wherever possible.
        for h in reversed(fixed_lines.GROUP):
            i, j = h[4:]
            if i < j:
                forms[i, j] = matrix(field, [edge_forms([r[k] for k in h], t) for r in basis])
        coeffs = cubic_coefficients(basis, t, triples)
        totals = [curve(0) for _ in indices]
        count = 0
        for entry in batched_lines(coeffs):
            count += 1
            line = matrix(field, 2, 5, entry)
            for h, i in enumerate(indices):
                totals[h] += edge_value(line, forms, i, 5, curve, chart)
        assert count == data["count"]
        for i, point in zip(indices, totals):
            assert point == curve(data["logs"][i]*generator)


if __name__ == "__main__":
    import sys
    source = sys.argv[1] if len(sys.argv) > 1 else HERE / "rational_pair_97.json"
    with open(source) as stream:
        data = json.load(stream)
    _, triples = run_path(str(SEED / "elliptic-factor.py"))["cubic_identity"]()
    for result in data["markings"]:
        verify_marking(result, triples)
    print("Both markings agree on all five raw coordinates.")
