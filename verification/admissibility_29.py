"""Finite checks in Peng's admissibility conditions for the fifth symmetric power."""

import json

from sage.all import EllipticCurve, GF, PolynomialRing, QQ, kronecker, prime_divisors


def main():
    curve = EllipticCurve([0, -1, 0, -77, 289])
    ell = 29
    k = GF(ell)
    quadratic_field = GF(ell**2, 'u')
    x = PolynomialRing(quadratic_field, 'x').gen()

    def trace(p):
        # Count the points a second way directly on the displayed minimal equation.
        a = -sum(kronecker(n**3-n**2-77*n+289, p) for n in range(p))
        assert a == curve.ap(p)
        return int(a)

    def roots(p):
        return (x*x - trace(p)*x + p).roots(multiplicities=False)

    assert curve.conductor() == 176 and curve.discriminant() == -2**8 * 11**3
    vj = [int(curve.j_invariant().valuation(p)) for p in (2, 11)]
    assert vj == [13, -3] and curve.has_split_multiplicative_reduction(11)
    assert kronecker(trace(5)**2-20, ell) == -1
    assert list(prime_divisors(12*11*132)) == [2, 3, 11]
    local_orders = {str(q): int(k(q).multiplicative_order()) for q in (4, 3, 11)}
    assert all(v > 6 for v in local_orders.values())
    a, b = roots(3)
    ratio = a/b
    assert all(ratio**j != 3 for j in range(-5, 6))
    # Every possible good supersingular reduction over F4 has an even trace.
    good_at_two = {}
    for t in (-4, -2, 0, 2, 4):
        rb = (x*x-t*x+4).roots(multiplicities=False)
        quotient = rb[0]/rb[-1]
        good_at_two[str(t)] = int(quotient.multiplicative_order())
        assert all(quotient**j != 4 for j in range(-5, 6))

    p = 13
    assert kronecker(3, p) == 1 and kronecker(-11, p) == -1
    a, b = roots(p)
    # Arithmetic Frobenius on Sym^5 T(-2), squared at an inert prime.
    h = sorted(int(k(a**(2*(5-i)) * b**(2*i) / p**4)) for i in range(6))
    assert len(set(h)) == 6 and h.count(1) == 1 and int(k(-p)) not in h
    assert k(p)**2 != 1

    p = 23
    assert kronecker(3, p) == kronecker(-11, p) == 1
    a, b = roots(p)
    satake_ratios = sorted({int(k((a/b)**j)) for j in range(-5, 6) if j})
    assert p not in satake_ratios and 1 not in satake_ratios
    assert int(k(p).multiplicative_order()) > 6

    # Show the Q_ell class cannot be accounted for by global torsion.
    det = PolynomialRing(QQ, 'T')
    T = det.gen()
    u, v = -3, 5
    traces = [2, u]
    for _ in range(2, 6):
        traces.append(u*traces[-1]-v*traces[-2])
    polynomial = det.one()
    for i in range(3):
        polynomial *= T*T-QQ(v)**(i-2)*traces[5-2*i]*T+v
    assert polynomial(1) == QQ(10044)/125 and k(polynomial(1)) == 14
    print(json.dumps(dict(ell=ell, vj_at_2_and_11=vj,
                          determinant_at_5_mod_29=int(k(polynomial(1))),
                          discriminant_at_5=int(k(trace(5)**2-20)),
                          orders_of_residue_sizes=local_orders,
                          good_at_2_trace_to_ratio_order=good_at_two,
                          frobenius_ratio_order_at_3=int(ratio.multiplicative_order()),
                          inert_13=dict(trace=trace(13), squared_eigenvalues=h),
                          split_23=dict(trace=trace(23), satake_ratios=satake_ratios)),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
