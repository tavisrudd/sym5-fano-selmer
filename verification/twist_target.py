"""Identify the twist on the marked pencil and check the proposed local tests."""
import json
from pathlib import Path
from runpy import run_path

from sage.all import EllipticCurve, GF, QQ, pari


def main():
    source = Path(__file__).resolve().parent / "elliptic-factor.py"
    pencil = run_path(str(source))
    root, quotient = pencil["elliptic_models"]()
    original, _ = pencil["cubic_identity"]()
    curve = EllipticCurve(QQ, [-189, -999])
    d = -19
    twist = EllipticCurve(QQ, [curve.a4() * d**2, curve.a6() * d**3])
    assert quotient.a4()(3) == curve.a4() * 12**4
    assert quotient.a6()(3) == curve.a6() * 12**6
    assert root.a4()(9) == twist.a4() * 12**4
    assert root.a6()(9) == twist.a6() * 12**6
    assert QQ(6) / (9 - 1) == QQ(3) / 4

    # Pair reciprocal eigenvalues on the twisted fifth symmetric power at 5.
    # The three quadratic factors have constant term 5.
    p0, trace = QQ(5), QQ(-3)
    assert twist.ap(5) == curve.ap(5) == trace
    power_sum = [QQ(2), trace]
    for i in range(2, 6):
        power_sum.append(trace * power_sum[i-1] - p0 * power_sum[i-2])
    determinant = QQ(1)
    for i in range(3):
        determinant *= 1 + p0 - p0**(i-2) * power_sum[5-2*i]
    assert determinant == QQ(10044) / 125

    local_tests = []
    for p, ell in [(23, 7), (31, 37)]:
        pencil["check_smooth"](original, GF(p), GF(p)(3) / 4)
        order = int(twist.change_ring(GF(p)).cardinality())
        assert order % ell == 0 and order % ell**2 != 0
        residue = int(GF(ell)(determinant))
        assert residue
        local_tests.append(dict(prime=p, coefficient_prime=ell, order=order,
                                determinant_at_five_mod_ell=residue))

    analytics = []
    for parameter, elliptic in [(1, curve), (d, twist)]:
        data = pari.ellinit(list(elliptic.a_invariants())).lfunsympow(5)
        analytics.append(dict(twist=parameter, conductor=int(data.lfunparams()[0]),
                              root_number=int(data[5])))
    print(json.dumps(dict(twist=d, s=9, t="3/4",
                          coefficients=[int(twist.a4()), int(twist.a6())],
                          local_tests=local_tests, analytic_parameters=analytics),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
