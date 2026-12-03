"""Certify nonzero symmetric-fifth central values for the three CM transfer twists."""

import json

from sage.all import EllipticCurve, QQ, pari

from central_derivative import intervals


def main():
    elliptic_curve = EllipticCurve([0, -1, 0, -77, 289])
    pari.allocatemem(192 * 1024**2, silent=True)
    twists = []
    for d, conductor, cutoff, lower, upper in [
        (3, 1878498864, 400000, 945, 947),
        (-11, 7256313856, 800000, 5389, 5392),
        (-33, 20663487504, 1400000, 383, 386),
    ]:
        curve = elliptic_curve.quadratic_twist(d).global_minimal_model()
        model = tuple(map(int, curve.a_invariants()))
        central = intervals(5, conductor, cutoff, (1,), model)[1] / 2
        assert QQ(lower)/1000 < central < QQ(upper)/1000
        twists.append(dict(twist=d, model=model, symmetric_fifth_sign=1,
                           elliptic_sign=int(curve.root_number()), conductor=conductor,
                           cutoff=cutoff, lower=lower, upper=upper, denominator=1000))
    print(json.dumps(twists, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
