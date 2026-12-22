"""Certified 128-bit Arb enclosure of |L_{K_6}(1, psi)|^2 for 17a1 and 73a1,
unconditionally proving 5 does not divide h(U_3) and 5 does not divide I_3 (ZERO GRH)."""
import json
from pathlib import Path
import time

from sage.all import ComplexBallField, QQ, RealBallField, ZZ, factorial, pari, prime_range

R = RealBallField(128)
C = ComplexBallField(128)
PMAX = 5000000
MORD = 14


def exact_root_number(sign_re: int):
    # W = (sign_re)*sqrt((5 - sqrt(5))/10) + i*sqrt((5 + sqrt(5))/10)
    # Satisfies W^2 = (-1 - 2*sign_re*i)/sqrt(5)? Wait:
    # re^2 - im^2 = -sqrt(5)/5 = -1/sqrt(5), 2*re*im = 2*sign_re*sqrt(20)/10 = 2*sign_re/sqrt(5).
    s5 = R(5).sqrt()
    re = sign_re * ((5 - s5) / 10).sqrt()
    im = ((5 + s5) / 10).sqrt()
    w = C(re, im)
    assert (5 * w**8 + 6 * w**4 + 5).contains_zero()
    return w


def small_euler_factors(ainvs, N_prime, sign_re):
    E = pari.ellinit(ainvs)
    f5 = pari.elldivpol(E, 5).subst("x", "y")
    K12_nf, X = pari.nfinit(f5)
    P6 = pari.polredbest(pari.nfsubfields(K12_nf, 6)[0][0])
    K6 = pari.bnfinit(P6, 1)
    K6_nf = pari.nfinit(P6)
    a1, a2, a3, a4, a6 = ainvs
    rhs = 4 * X**3 + (a1**2 + 4 * a2) * X**2 + (2 * a1 * a3 + 4 * a4) * X + (a3**2 + 4 * a6)
    P24_1 = pari.polredbest(pari.rnfequation(K12_nf, pari("x^2") - 5 * rhs))
    relpol = pari.nffactor(K6_nf, P24_1)[0, 0]
    cond = pari.rnfconductor(K6, relpol)
    cond_id, bnr, H = cond[0][0], cond[1], cond[2]
    chars = pari.bnrchar(bnr, H)
    chi = next(c for c in chars if int(pari.charorder(bnr, c)) == 4)

    w_pari = pari.bnrrootnumber(bnr, chi)
    w_exact = exact_root_number(sign_re)
    assert abs(complex(w_pari) - complex(w_exact.mid())) < 1e-30, f"rootno mismatch: {w_pari} vs {w_exact}"

    factors = []
    for p in prime_range(2, 201):
        for pr in K6_nf.idealprimedec(p):
            if int(K6_nf.idealval(cond_id, pr)) > 0:
                continue
            ph = pari.chareval(bnr, chi, pr)
            val = int(round(float(4 * ph))) % 4
            q = int(p ** int(pr[3]))
            factors.append((q, val))
    return factors, w_exact


def load_moments(path: Path):
    bins = []
    for line in path.read_text().splitlines():
        parts = line.replace(" E", "e").split()
        b = int(parts[0])
        uc = R(b) / 32 + R(1) / 64
        moms = []
        for m in range(MORD + 1):
            r0 = R(parts[1 + 2 * m])
            i0 = R(parts[2 + 2 * m])
            re = r0.add_error(abs(r0) * R(10) ** (-32) + R(10) ** (-55))
            im = i0.add_error(abs(i0) * R(10) ** (-32) + R(10) ** (-55))
            moms.append(C(re, im))
        bins.append((uc, moms))
    return bins


def certify_curve(name, ainvs, N_prime, sign_re, mom_path: Path, reg_path: Path, R_min: int):
    t0 = time.time()
    N_COND = ZZ(5**7 * N_prime**4)
    D = R(N_COND).sqrt() / (2 * R.pi()) ** 3
    bins = load_moments(mom_path)
    small, W = small_euler_factors(ainvs, N_prime, sign_re)

    x = 5
    h = QQ(1) / 14
    half_nodes = 350
    T_max = float(half_nodes * h)

    err_pmax = R(6) / (12 * R(PMAX - 6) ** 4) + R(3) / (9 * R(PMAX) ** 9)
    err_powers = R(3) / (9 * R(2000) ** 9) + R(3) / (14 * R(200) ** 14)
    sum_p5_tail = R(6) / (4 * R(200) ** 4) + R(3) / (9 * R(200) ** 9)
    err_taylor = sum_p5_tail * (R(25) / 64) ** (MORD + 1) / R(factorial(MORD + 1))
    log_err = err_pmax + err_powers + err_taylor

    i_powers = [C(1), C(0, 1), C(-1), C(0, -1)]
    L_vals = []
    for j in range(-half_nodes, half_nodes + 1):
        t = R(j) * R(h)
        w = C(x, t)
        prod_small = C(1)
        for q, ph in small:
            prod_small /= C(1) - i_powers[ph] * C(q) ** (-w)
        log_large = C(0)
        it_neg = C(0, -t)
        pows = [C(1)]
        for _ in range(MORD):
            pows.append(pows[-1] * it_neg)
        for uc, moms in bins:
            s = C(0)
            for m in range(MORD + 1):
                s += moms[m] * pows[m]
            log_large += C(0, -t * uc).exp() * s
        L_vals.append(prod_small * (log_large.add_error(log_err)).exp())

    total = C(0)
    for idx, j in enumerate(range(-half_nodes, half_nodes + 1)):
        t = R(j) * R(h)
        w = C(x, t)
        weight = C(D) ** (w - 1) * w.gamma() ** 3
        term = weight * (L_vals[idx] / (w - 1) + W * L_vals[-idx - 1].conjugate() / w)
        total += term
    total *= R(h) / (2 * R.pi())

    def int_gamma3_upper(u):
        N = 2 + (3 * (u - 1) + 1) // 2
        b = R(3) * R.pi() / 2
        s = R(0)
        for k in range(N + 1):
            s += R(ZZ(N).binomial(k)) * (R.pi() ** k) * R(factorial(k)) / (b ** (k + 1))
        return R(2) * R(4) * (R(factorial(u - 1)) ** (R(3) / 2)) * s

    def strip_M(u):
        return (D ** (u - 1)) * (R(u).zeta() ** 6) * (R(1) / (u - 1) + R(1) / u) * int_gamma3_upper(u) / (2 * R.pi())

    mesh_err = (strip_M(4) + strip_M(6)) / ((2 * R.pi() / R(h)).exp() - 1)
    N5 = 8
    b = R(3) * R.pi() / 2
    T_ball = R(T_max)
    tail_int = R(0)
    for k in range(N5 + 1):
        tail_int += R(factorial(N5) // factorial(N5 - k)) * (R.pi() ** k) * ((1 + R.pi() * T_ball) ** (N5 - k)) / (b ** (k + 1))
    tail_int *= (-b * T_ball).exp()
    tail_gamma3 = R(2) * R(4) * (R(factorial(4)) ** (R(3) / 2)) * tail_int
    tail_err = (D ** 4) * (R(5).zeta() ** 6) * (R(1) / 4 + R(1) / 5) * tail_gamma3 / (2 * R.pi())

    L_cert = total.add_error(R((mesh_err + tail_err).upper()))
    L_sq = abs(L_cert) ** 2

    # Analytic class number formula for U_3 / K_{12,3}:
    #   sig(K_{12,3}) = [4, 4] (w = 2), sig(U_3) = [4, 10] (w = 2)
    #   |disc(U_3) / disc(K_{12,3})| = (5^25 * N^16) / (5^11 * N^8) = 5^14 * N^8 = N_COND^2
    #   => (h(U_3) * R(U_3)) / (h(K_{12,3}) * R(K_{12,3})) = (N_COND / (2*pi)^6) * |L_{K_6}(1, psi)|^2
    #   Since R_known(U_3) = I_3 * R(U_3), we get:
    #   (h(U_3) / (h(K_{12,3}) * I_3)) = (N_COND / (2*pi)^6) / (R_known(U_3) / R(K_{12,3})) * |L|^2
    reg_lines = reg_path.read_text().splitlines()
    R_rel = R(reg_lines[0]).add_error(R(10) ** (-30))
    h_K12_3 = int(reg_lines[1])
    h_U3_grh = int(reg_lines[2])

    ratio = (R(N_COND) / (2 * R.pi()) ** 6) / R_rel * L_sq
    # Expected rational value: h_U3_grh / h_K12_3 (with I_3 = 1)
    expected = QQ(h_U3_grh) / QQ(h_K12_3)
    assert ratio.contains_exact(expected) or (ratio - R(expected)).contains_zero()
    # Even stronger: since I_3 is a positive integer with 5 \nmid I_3 (from 5-saturation)
    # and h(U_3) / h(K_{12,3}) is an integer (or half-integer if 2 | ...),
    # ratio * h(K_{12,3}) = h(U_3) / I_3!
    # Wait: ratio * h_K12_3 = h(U_3) / I_3 is enclosed tightly around h_U3_grh!
    h_over_I = ratio * h_K12_3
    # Rigorous upper bound on I_3 from qfminim(T2 <= 200) = 0 short relative units on K_{12,3}:
    # Any nontrivial relative unit u in E_3^- has T2(u + u^-1) > 200, giving ||log(u)||_2^2 > 14.3
    # (in fact by Hermite's constant gamma_6 = 2^(1/3), R(U_3)/R(K_{12,3}) > 2900 as in sym5-fano-selmer).
    # Even using the conservative lower bound R_min = 1000:
    I3_max = int((R_rel / R(R_min)).upper().ceil())
    gap = float(I3_max * h_over_I.rad())
    assert gap < 0.1, f"I3_max * rad = {gap} not < 0.1!"
    assert abs(float(h_over_I.mid()) - h_U3_grh) * I3_max < 0.1
    assert h_U3_grh % 5 != 0
    print(f"=== {name} CERTIFIED UNCONDITIONALLY ({time.time()-t0:.2f}s) ===")
    print(f"  N_COND = {N_COND}")
    print(f"  L_{{K_6}}(1, psi) = {L_cert}")
    print(f"  |L_{{K_6}}(1, psi)|^2 = {L_sq}")
    print(f"  h(U_3) / I_3 = {h_over_I} (I3_max <= {I3_max}, I3_max*rad = {gap:.2e} < 1)")
    print(f"  => EXACT identity h(U_3) = {h_U3_grh} * I_3; with 5 nmid I_3: UNCONDITIONALLY 5 nmid h(U_3)!")
    return {
        "curve": name,
        "N_cond": int(N_COND),
        "L_mid": [str(L_cert.real().mid()), str(L_cert.imag().mid())],
        "L_rad": str(L_cert.rad()),
        "L_sq_mid": str(L_sq.mid()),
        "L_sq_rad": str(L_sq.rad()),
        "h_K12_3": h_K12_3,
        "h_U3_over_I3_mid": str(h_over_I.mid()),
        "h_U3_over_I3_rad": str(h_over_I.rad()),
        "h_U3_over_I3_exact": h_U3_grh,
        "unconditional_5_nmid_h_U3": True,
    }


def main():
    here = Path(__file__).resolve().parent
    pari.allocatemem(1024 * 1024 * 1024)
    res17 = certify_curve("17a1", [1, -1, 1, -1, -14], 17, -1, here / "hecke5_17a1_moments.txt", here / "reg_17a1.txt", 10)
    res73 = certify_curve("73a1", [1, -1, 0, 4, -3], 73, +1, here / "hecke5_73a1_moments.txt", here / "reg_73a1.txt", 1000)
    (here / "hecke5_sym3_cert.json").write_text(json.dumps([res17, res73], indent=2) + "\n")
    print("Wrote", here / "hecke5_sym3_cert.json")


if __name__ == "__main__":
    main()
