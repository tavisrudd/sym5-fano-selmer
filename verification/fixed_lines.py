"""Weighted Frobenius fixed lines of the marked Fano surface over F_29."""
from itertools import combinations, product
from pathlib import Path
import runpy

import numpy as np
from sage.all import EllipticCurve, GF, PolynomialRing, QQ, matrix, vector

INCIDENCE = runpy.run_path(str(Path(__file__).with_name('fano-shadow.py')))
GROUP = INCIDENCE['marked_permutations']()
PRIME = 29
IDENTITY = tuple(range(6))


def inverse(g):
    return tuple(g.index(i) for i in IDENTITY)


def compose(g, h):
    return tuple(g[i] for i in h)


def conjugate(h, g):
    return compose(compose(h, g), inverse(h))


def class_representatives():
    classes = {tuple(sorted(GROUP.index(conjugate(h, g)) for h in GROUP)) for g in GROUP}
    return [GROUP[indices[0]] for indices in sorted(classes)]


def unmark(row):
    a = (row[0]+row[1])/2
    b = (row[2]+row[3])/2
    return ((a+2*b)/3, (-2*a-b)/3, (row[0]-row[1])/6, (row[2]-row[3])/2,
            (row[4]-row[5])/2)


def descent(g):
    cycles = []
    seen = set()
    for j in IDENTITY:
        if j in seen:
            continue
        cycle = []
        i = j
        while i not in seen:
            cycle.append(i)
            seen.add(i)
            i = g[i]
        cycles.append(cycle)
    degree = max(map(len, cycles))
    field = GF(PRIME**degree, name='v') if degree > 1 else GF(PRIME)
    rows = []
    for cycle in cycles:
        for j in range(len(cycle)):
            value = field.gen()**j if len(cycle) > 1 else field.one()
            row = [field.zero()]*6
            for i in cycle:
                row[i] = value
                value = value**PRIME
            rows.append(row)
    sums = matrix(GF(PRIME), 1, 6, [int(sum(row)) for row in rows])
    basis = sums.right_kernel_matrix().change_ring(field)*matrix(field, rows)
    ring = PolynomialRing(field, names=('x0','x1','x2','x3','x4'))
    cubic = INCIDENCE['cubic'](*unmark(vector(ring, ring.gens())*basis))
    assert all(c**PRIME == c for c in cubic.coefficients())
    coeff = [(tuple(e), int(c)) for e,c in cubic.dict().items()]
    return degree, field, basis, coeff


def chart_points(fixed, free):
    rows = np.tile(np.array(fixed, dtype='int64'), (PRIME**len(free), 1))
    if free:
        rows[:, free] = np.indices([PRIME]*len(free)).reshape((len(free), -1)).T
    return rows


def cubic_zeros(rows, coeff):
    gradient = np.zeros_like(rows)
    values = np.zeros(len(rows), dtype='int64')
    for exponents, c in coeff:
        i,j,k = [i for i in range(5) for _ in range(exponents[i])]
        values += c*rows[:,i]*rows[:,j]*rows[:,k]
        for a,b,d in ((i,j,k),(j,k,i),(k,i,j)):
            gradient[:,a] += c*rows[:,b]*rows[:,d]
    mask = values % PRIME == 0
    return rows[mask], gradient[mask] % PRIME


def rational_lines(coeff):
    # Every line has exactly one reduced echelon basis. Test all four coefficients.
    for i,j in combinations(range(5), 2):
        first, second = [0]*5, [0]*5
        first[i], second[j] = 1, 1
        a, da = cubic_zeros(chart_points(first, [h for h in range(i+1,5) if h != j]), coeff)
        b, db = cubic_zeros(chart_points(second, list(range(j+1,5))), coeff)
        zeros = ((da@b.T) % PRIME == 0) & ((a@db.T) % PRIME == 0)
        for r,s in zip(*zeros.nonzero()):
            yield tuple(a[r].tolist() + b[s].tolist())


def evaluate(row, other, curve):
    v,w,q,y,h = row
    V,W,Q,Y,H = other
    det = v*W-w*V
    if det:
        a,b = (q*W-w*Q)/det, (v*Q-q*V)/det
        c,d = (y*W-w*Y)/det, (v*Y-y*V)/det
        e,f = (h*W-w*H)/det, (v*H-h*V)/det
        if not a:
            t = b*b
            return curve(1-t, e*t+f+b*(c*t+d))
        ai = 1/a
        m,n = e+a*d+c*(ai-b), f+b*d-c*b*b*ai
        x = m*m-2+(1-2*a*b)*ai*ai
        return curve(x, m*x-m-n)
    det = q*W-w*Q
    if det:
        b,c,f = (q*V-v*Q)/det, (y*W-w*Y)/det, (q*H-h*Q)/det
        mean = f+c*b
        return 2*curve(1-b, mean) if mean else curve(0)
    if v*Q-q*V:
        return curve(0)
    return None


def edge_coordinates(line, markings, curve):
    first = vector(curve.base_field(), line[:5])
    second = vector(curve.base_field(), line[5:])
    edges = {}
    offsets = {5:curve(0)}
    for i,j,forms in markings:
        if i in offsets and j in offsets:
            continue
        point = evaluate(first*forms, second*forms, curve)
        if point is None:
            continue
        edges[i,j] = point
        for _ in range(5):
            for (a,b),value in edges.items():
                if a in offsets and b not in offsets:
                    offsets[b] = offsets[a]-value
                if b in offsets and a not in offsets:
                    offsets[a] = offsets[b]+value
        if len(offsets) == 6:
            return [offsets[i] for i in range(5)]
    raise ArithmeticError('The available incidence maps do not connect the labels')


def frobenius_matrix(basis):
    minor = basis.matrix_from_columns(basis.pivots())
    return (minor.apply_map(lambda x:x**PRIME)*minor.inverse()).change_ring(GF(PRIME))


def closed_point_sum(lines, markings, curve, basis, degree):
    transform = frobenius_matrix(basis)
    remaining = set(lines)
    counts = {}
    total = [curve(0) for _ in range(5)]
    while remaining:
        start = next(iter(remaining))
        point = start
        length = 0
        while point in remaining:
            remaining.remove(point)
            moved = matrix(GF(PRIME), 2, 5, point)*transform
            point = tuple(map(int, moved.echelon_form().list()))
            length += 1
        assert point == start and degree % length == 0
        counts[length] = counts.get(length, 0)+1
        values = edge_coordinates(start, reversed(markings), curve)
        for _ in range(length):
            total = [a+b for a,b in zip(total, values)]
            values = [curve([v**PRIME for v in P]) for P in values]
    return counts, total


def fixed_trace(g):
    degree, field, basis, coeff = descent(g)
    curve = EllipticCurve(field, [-9,9])
    small = EllipticCurve(GF(PRIME), [-9,9])
    generator = small(0,3)
    assert generator.order() == small.cardinality() == 33
    logs = {tuple(i*generator):i for i in range(33)}
    lines = list(rational_lines(coeff))
    trace = sum(g[i] == i for i in IDENTITY)-1
    trace_square = sum(g[g[i]] == i for i in IDENTITY)-1
    expected = 1+PRIME**2+3*(1+PRIME)*trace+(9*trace**2-(9-2*PRIME)*trace_square)//2
    assert len(lines) == expected
    edges = {}
    for h in GROUP:
        i,j = h[4],h[5]
        if i<j:
            edges[i,j] = matrix(field, [unmark([r[k] for k in h]) for r in basis])
    markings = [(i,j,edges[i,j]) for i,j in sorted(edges, key=lambda ij:(5 not in ij,ij))]
    total = [curve(0) for _ in range(5)]
    for line in lines:
        values = edge_coordinates(line, markings, curve)
        total = [a+b for a,b in zip(total,values)]
    counts, check = closed_point_sum(lines, markings, curve, basis, degree)
    assert total == check
    values = [logs[tuple(small(tuple(map(int,P))))] for P in total]
    return {'permutation':list(g), 'count':len(lines), 'closed_points':counts, 'logs':values}


def calibration():
    # The second elliptic quotient of the same genus-two incidence curve.
    E = EllipticCurve(QQ, [-9,9])
    base = matrix(QQ, [(0,0,1,-1,0,0),(0,0,0,0,1,-1)])
    target = next(h for h in GROUP if h[4:] == (2,3))
    v = PolynomialRing(QQ,'v').gen()
    images = []
    for g in [(0,2,1,4,3,5),(0,3,1,5,2,4)]:
        line = matrix(QQ, [[r[k] for k in inverse(g)] for r in base])
        rows = matrix(QQ, [unmark(r) for r in line])
        rows = rows[:,:2].inverse()*rows
        a,c,e = rows[0][2:]
        b,d,f = rows[1][2:]
        q = a*v+b
        quad = q*q-v
        h = e*v+f+q*(c*v+d)
        x = (v.inverse_mod(quad)+2) % quad
        y = (h*(q**3).inverse_mod(quad)) % quad
        slope = y[1]/x[1]
        intercept = y[0]-slope*x[0]
        x3 = slope**2-2*x[0]+x[1]*quad[1]/quad[2]
        other = matrix(QQ, [unmark([r[i] for i in target]) for r in line])
        images.append((E(x3,-slope*x3-intercept), evaluate(other[0],other[1],E)))
    (u,v),(u2,v2) = images
    assert u-u2 == v2-v and (u-u2)[0].denominator() == 361
    return [[list(map(str,P.xy())) for P in pair] for pair in images]
