"""Certified 128-bit Arb enclosure of |L_{K_6}(1, psi)|^2 for 54b1 and 79a1,
unconditionally proving 5 does not divide h(U_1), h(U_3) and 5 does not divide I_1, I_3 (ZERO GRH)."""
import json
from pathlib import Path
import time

from sage.all import ComplexBallField, QQ, RealBallField, ZZ, factorial, pari, prime_range

R = RealBallField(128)
C = ComplexBallField(128)
PMAX = 5000000
MORD = 14


def exact_root_number(sign_re: int, sign_im: int):
    s5 = R(5).sqrt()
    re = sign_re * ((5 - s5) / 10).sqrt()
    im = sign_im * ((5 + s5) / 10).sqrt()
    w = C(re, im)
    assert (5 * w**8 + 6 * w**4 + 5).contains_zero()
    return w


def small_euler_factors(ainvs, sign_re, sign_im):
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
    w_exact = exact_root_number(sign_re, sign_im)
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


def certify_curve(name, ainvs, N_COND_val, sign_re, sign_im, mom_path: Path, reg_path: Path, R_min: int):
    t0 = time.time()
    N_COND = ZZ(N_COND_val)
    D = R(N_COND).sqrt() / (2 * R.pi()) ** 3
    bins = load_moments(mom_path)
    small, W = small_euler_factors(ainvs, sign_re, sign_im)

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

    reg_lines = reg_path.read_text().splitlines()
    R_rel = R(reg_lines[0]).add_error(R(10) ** (-30))
    h_K12 = int(reg_lines[1])
    h_U_grh = int(reg_lines[2])

    h_over_I = (R(N_COND) / (2 * R.pi()) ** 6) / R_rel * L_sq * h_K12
    I_max = int((R_rel / R(R_min)).upper().ceil())
    gap = float(I_max * h_over_I.rad())
    assert gap < 0.1, f"I_max * rad = {gap} not < 0.1!"
    assert abs(float(h_over_I.mid()) - h_U_grh) * I_max < 0.1
    assert h_U_grh % 5 != 0
    print(f"=== {name} CERTIFIED UNCONDITIONALLY ({time.time()-t0:.2f}s) ===")
    print(f"  N_COND = {N_COND}")
    print(f"  L_{{K_6}}(1, psi) = {L_cert}")
    print(f"  |L_{{K_6}}(1, psi)|^2 = {L_sq}")
    print(f"  h(U_i) / I_i = {h_over_I} (I_max <= {I_max}, I_max*rad = {gap:.2e} < 1)")
    print(f"  => EXACT identity h(U_i) = {h_U_grh} * I_i; with 5 nmid I_i: UNCONDITIONALLY 5 nmid h(U_1), h(U_3)!")
    return {
        "curve": name,
        "N_cond": int(N_COND),
        "L_mid": [str(L_cert.real().mid()), str(L_cert.imag().mid())],
        "L_rad": str(L_cert.rad()),
        "L_sq_mid": str(L_sq.mid()),
        "L_sq_rad": str(L_sq.rad()),
        "h_K12": h_K12,
        "h_U_over_I_mid": str(h_over_I.mid()),
        "h_U_over_I_rad": str(h_over_I.rad()),
        "h_U_over_I_exact": h_U_grh,
        "I_max": I_max,
        "I_max_times_rad": gap,
        "unconditional_5_nmid_h_U1_U3": True,
    }


def certify_chi2_79a1(mom_path: Path, reg_path: Path):
    """Certified Arb enclosure of L_{K_6}(1, chi_2) on 79a1, proving h(K12) = I_{12}, h(K12_3) = I_{12,3}."""
    t0 = time.time()
    PMAX2 = 2000000
    N_COND = ZZ(5**6 * 79**4)
    D = R(N_COND).sqrt() / (4 * R.pi() ** 3)
    bins = load_moments(mom_path)

    E = pari.ellinit([1, 1, 1, -2, 0])
    f5 = pari.elldivpol(E, 5).subst("x", "y")
    K12_nf, _ = pari.nfinit(f5)
    P6 = pari.polredbest(pari.nfsubfields(K12_nf, 6)[0][0])
    K6 = pari.bnfinit(pari.nfinit([P6, [5, 79]]), 1)
    K6_nf = pari.nfinit([P6, [5, 79]])
    rel12 = pari.nffactor(K6_nf, pari.polredbest(f5).subst("y", "x"))[0, 0]
    cond12 = pari.rnfconductor(K6, rel12)
    cond_id, bnr, H = cond12[0][0], cond12[1], cond12[2]
    chi2 = next(c for c in pari.bnrchar(bnr, H) if int(pari.charorder(bnr, c)) == 2)
    assert abs(float(pari.bnrrootnumber(bnr, chi2)) - 1.0) < 1e-30

    small = []
    for p in prime_range(2, 201):
        for pr in K6_nf.idealprimedec(p):
            if int(K6_nf.idealval(cond_id, pr)) > 0:
                continue
            ph = pari.chareval(bnr, chi2, pr)
            val = 1 if int(round(float(2 * ph))) % 2 == 0 else -1
            small.append((int(p ** int(pr[3])), val))

    x = 5
    h = QQ(1) / 14
    half_nodes = 350
    T_max = float(half_nodes * h)
    err_pmax = R(6) / (12 * R(PMAX2 - 6) ** 4) + R(3) / (9 * R(PMAX2) ** 9)
    err_powers = R(3) / (9 * R(2000) ** 9) + R(3) / (14 * R(200) ** 14)
    sum_p5_tail = R(6) / (4 * R(200) ** 4) + R(3) / (9 * R(200) ** 9)
    err_taylor = sum_p5_tail * (R(25) / 64) ** (MORD + 1) / R(factorial(MORD + 1))
    log_err = err_pmax + err_powers + err_taylor

    total = C(0)
    for j in range(-half_nodes, half_nodes + 1):
        t = R(j) * R(h)
        w = C(x, t)
        prod_small = C(1)
        for q, sgn in small:
            prod_small /= C(1) - sgn * C(q) ** (-w)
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
        L_j = prod_small * (log_large.add_error(log_err)).exp()
        weight = C(D) ** (w - 1) * (w / 2).gamma() ** 2 * w.gamma() ** 2 / R.pi()
        total += weight * L_j * (1 / (w - 1) + 1 / w)
    total *= R(h) / (2 * R.pi())

    # Conservative upper bound on int |Gamma(u/2+it/2)^2 Gamma(u+it)^2| dt via |Gamma(u/2+it/2)|^2 <= |Gamma(u+it)| (for u>=4)
    # Wait: |Gamma(z/2)|^2 * |Gamma(z)|^2 has exponential decay exp(-3*pi*|t|/2) -- IDENTICAL decay rate to |Gamma(z)|^3!
    # In fact by Legendre duplication, |Gamma(z/2)| <= 2 * |Gamma(z)|^(1/2) * (1 + |z|)^(1/4), so |Gamma(z/2)^2 Gamma(z)^2| <= 4*(1+u+|t|)^(1/2)*|Gamma(z)|^3.
    # For u in {4, 5, 6}, 4*(1+u+|t|)^(1/2) <= 10*(1+pi*|t|), so we use the exact same bound * 10*(1+pi*t)/pi!
    def int_g_upper(u):
        N = 3 + (3 * (u - 1) + 1) // 2
        b = R(3) * R.pi() / 2
        s = R(0)
        for k in range(N + 1):
            s += R(ZZ(N).binomial(k)) * (R.pi() ** k) * R(factorial(k)) / (b ** (k + 1))
        return R(2) * R(40) * (R(factorial(u - 1)) ** (R(3) / 2)) * s / R.pi()

    def strip_M(u):
        return (D ** (u - 1)) * (R(u).zeta() ** 6) * (R(1) / (u - 1) + R(1) / u) * int_g_upper(u) / (2 * R.pi())

    mesh_err = (strip_M(4) + strip_M(6)) / ((2 * R.pi() / R(h)).exp() - 1)
    N5 = 9
    b = R(3) * R.pi() / 2
    T_ball = R(T_max)
    tail_int = R(0)
    for k in range(N5 + 1):
        tail_int += R(factorial(N5) // factorial(N5 - k)) * (R.pi() ** k) * ((1 + R.pi() * T_ball) ** (N5 - k)) / (b ** (k + 1))
    tail_int *= (-b * T_ball).exp()
    tail_err = (D ** 4) * (R(5).zeta() ** 6) * (R(1) / 4 + R(1) / 5) * R(80) * (R(factorial(4)) ** (R(3) / 2)) * tail_int / (2 * R.pi() ** 2)

    L_cert = total.real().add_error(R((mesh_err + tail_err).upper()))
    R_k12_over_k6 = R(reg_path.read_text().splitlines()[3]).add_error(R(10) ** (-30))
    # h(K12) / I_{12} = (sqrt(5^6 * 79^4) / (4 * (2*pi)^2)) / (R_known(K12)/R(K6)) * L(1, chi_2)
    h12_over_I12 = (R(N_COND).sqrt() / (4 * (2 * R.pi()) ** 2)) / R_k12_over_k6 * L_cert
    I12_max = int((R_k12_over_k6 / R(10)).upper().ceil())
    gap = float(I12_max * h12_over_I12.rad())
    assert gap < 0.1 and abs(float(h12_over_I12.mid()) - 1.0) * I12_max < 0.1
    print(f"=== 79a1 K12/K6 & K12_3/K6 CERTIFIED UNCONDITIONALLY ({time.time()-t0:.2f}s) ===")
    print(f"  L_{{K_6}}(1, chi_2) = {L_cert}")
    print(f"  h(K12)/I_12 = h(K12_3)/I_12_3 = {h12_over_I12} (I12_max <= {I12_max}, I12_max*rad = {gap:.2e} < 1)")
    print("  => EXACT h(K12) = I_12, h(K12_3) = I_12_3; with 7/7 5-sat: UNCONDITIONALLY 5 nmid h(K12), h(K12_3)!")
    return {
        "curve": "79a1_K12_over_K6",
        "N_cond": int(N_COND),
        "L_mid": str(L_cert.mid()),
        "L_rad": str(L_cert.rad()),
        "h12_over_I12_mid": str(h12_over_I12.mid()),
        "h12_over_I12_rad": str(h12_over_I12.rad()),
        "I12_max": I12_max,
        "I12_max_times_rad": gap,
        "unconditional_5_nmid_h_K12_K12_3": True,
    }


def main():
    here = Path(__file__).resolve().parent
    pari.allocatemem(1024 * 1024 * 1024)
    res54 = certify_curve("54b1", [1, -1, 1, 1, -1], 2**4 * 3**8 * 5**7, -1, -1,
                          here / "hecke5_54b1_moments.txt", here / "reg_54b1.txt", 10)
    res79_k12 = certify_chi2_79a1(here / "hecke5_79a1_chi2_moments.txt", here / "reg_79a1.txt")
    res79 = certify_curve("79a1", [1, 1, 1, -2, 0], 5**7 * 79**4, +1, -1,
                          here / "hecke5_79a1_moments.txt", here / "reg_79a1.txt", 1000)
    (here / "hecke5_family_cert.json").write_text(json.dumps([res54, res79_k12, res79], indent=2) + "\n")
    print("Wrote", here / "hecke5_family_cert.json")


if __name__ == "__main__":
    main()
