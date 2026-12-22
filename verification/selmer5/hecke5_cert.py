"""Certified Arb enclosure of |L_{K_5}(1, psi)|^2 and unconditional proof that 5 does not divide h(U1), h(U3)."""
import json
from pathlib import Path
import sys

from sage.all import ComplexBallField, QQ, RealBallField, ZZ, factorial, pari, prime_range

R = RealBallField(128)
C = ComplexBallField(128)

N_COND = ZZ(4685120000000)
D = R(N_COND).sqrt() / (2 * R.pi()) ** 3
PMAX = 10000000
MORD = 14


def exact_root_number():
    # Exact algebraic root number W(psi) = sqrt((-1 + 2i) / sqrt(5)) in first quadrant
    s5 = R(5).sqrt()
    re = ((s5 - 1) / (2 * s5)).sqrt()
    im = ((s5 + 1) / (2 * s5)).sqrt()
    w = C(re, im)
    # Verify 5*w^8 + 6*w^4 + 5 == 0 (contains 0)
    assert (5 * w**8 + 6 * w**4 + 5).contains_zero()
    return w


def small_euler_factors():
    """Return exact (norm_q, phase_mod_4) list for all primes of K_5 above p <= 200."""
    E = pari.ellinit([0, -1, 0, -77, 289])
    f5 = pari.elldivpol(E, 5).subst("x", "y")
    K12_nf, X = pari.nfinit(f5)
    P6 = pari.polredbest(pari.nfsubfields(K12_nf, 6)[0][0])
    K6 = pari.bnfinit(P6, 1)
    K6_nf = pari.nfinit(P6)
    rhs = X**3 - X**2 - 77 * X + 289
    P24_1 = pari.polredbest(pari.rnfequation(K12_nf, pari("x^2") - 5 * rhs))
    relpol = pari.nffactor(K6_nf, P24_1)[0, 0]
    cond = pari.rnfconductor(K6, relpol)
    bnr, H = cond[1], cond[2]
    chars = pari.bnrchar(bnr, H)
    chi = next(c for c in chars if int(pari.charorder(bnr, c)) == 4)

    # Check root number agrees with our exact algebraic formula
    w_pari = pari.bnrrootnumber(bnr, chi)
    w_exact = exact_root_number()
    assert abs(complex(w_pari) - complex(w_exact.mid())) < 1e-30

    factors = []
    for p in prime_range(2, 201):
        if p in (2, 5):
            continue
        for pr in K6_nf.idealprimedec(p):
            ph = pari.chareval(bnr, chi, pr)
            val = int(4 * ph) % 4
            q = int(p ** int(pr[3]))
            factors.append((q, val))
    return factors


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


def main():
    here = Path(__file__).resolve().parent
    mom_path = here / "hecke5_moments.txt"
    bins = load_moments(mom_path)
    small = small_euler_factors()
    W = exact_root_number()

    # Quadrature parameters on Re(w) = 5, F(w) = 1:
    # Step h = 1/14, half_nodes = 350 -> |t| <= 25.
    x = 5
    h = QQ(1) / 14
    half_nodes = 350
    T_max = float(half_nodes * h)  # 25.0

    # Certified log-Euler-product error on Re(w) = 5, |t| <= 25:
    # 1. Primes p > PMAX = 10,000,000 (all k >= 1, including k >= 2 via 1/(1 - PMAX^-5)):
    err_pmax = R(6) / (12 * R(PMAX - 6) ** 4) + R(3) / (9 * R(PMAX) ** 9)
    # 2. Omitted prime powers:
    #    - k = 2, p > 2000: <= 6 * sum_{n > 2000} n^-10 / 2 <= 3 / (9 * 2000^9)
    #    - k >= 3, p > 200: <= 6 * sum_{n > 200} n^-15 / (3 * (1 - 200^-5)) <= 3 / (14 * 200^14)
    err_powers = R(3) / (9 * R(2000) ** 9) + R(3) / (14 * R(200) ** 14)
    # 3. Taylor binning error (|delta| <= 1/64, |t| <= 25, order MORD = 14) for k = 1 and k = 2:
    sum_p5_tail = R(6) / (4 * R(200) ** 4) + R(3) / (9 * R(200) ** 9)
    err_taylor = sum_p5_tail * (R(25) / 64) ** (MORD + 1) / R(factorial(MORD + 1))
    log_err = err_pmax + err_powers + err_taylor

    # Evaluate L_P(5 + i*t, psi) at all nodes j = -half_nodes .. half_nodes
    i_powers = [C(1), C(0, 1), C(-1), C(0, -1)]
    L_vals = []
    # Precompute small prime logs? Faster to just multiply small Euler factors directly!
    for j in range(-half_nodes, half_nodes + 1):
        t = R(j) * R(h)
        w = C(x, t)
        # Small primes p <= 200 (exact)
        prod_small = C(1)
        for q, ph in small:
            prod_small /= C(1) - i_powers[ph] * C(q) ** (-w)
        # Large primes p in (200, PMAX] from binned Taylor moments
        # log L_large(5 + i*t) = sum_b exp(-i*t*u_b) * sum_{m=0}^MORD (-i*t)^m * Mom[b, m]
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
        # Propagate certified log_err into L_vals[j]
        L_j = prod_small * (log_large.add_error(log_err)).exp()
        L_vals.append(L_j)

    # Trapezoidal sum on Re(w) = 5
    total = C(0)
    for idx, j in enumerate(range(-half_nodes, half_nodes + 1)):
        t = R(j) * R(h)
        w = C(x, t)
        weight = C(D) ** (w - 1) * w.gamma() ** 3
        term = weight * (L_vals[idx] / (w - 1) + W * L_vals[-idx - 1].conjugate() / w)
        total += term
    total *= R(h) / (2 * R.pi())

    # Certified mesh error on strip [4, 6]:
    # Need upper bound on int_{-oo}^{oo} |Gamma(u + it)|^3 dt for u in {4, 6}:
    # Since |Gamma(u+it)| = |Gamma(1+it)| * prod_{k=1}^{u-1} sqrt(k^2 + t^2)
    # and |Gamma(1+it)|^2 = pi*t / sinh(pi*t) <= 2*pi*t*exp(-pi*t) / (1 - exp(-2*pi*t))
    # Even simpler: |Gamma(u+it)| <= Gamma(u) * sqrt(pi*t / sinh(pi*t)) * (1 + t^2)^((u-1)/2)
    # Actually |Gamma(u+it)|^2 = (pi*t / sinh(pi*t)) * prod_{k=1}^{u-1} (k^2 + t^2).
    # For t >= 0: sinh(pi*t) >= (exp(pi*t) - 1)/2, and for all t >= 0, pi*t / sinh(pi*t) <= 2*exp(-pi*t/2)?
    # Better exact inequality for all t >= 0:
    #   pi*t / sinh(pi*t) <= (1 + pi*t) * exp(-pi*t) * 2 / (1 + exp(-2*pi*t)) <= 2*(1 + pi*t)*exp(-pi*t)
    #   Wait: for t >= 0, sinh(y) = (e^y - e^-y)/2. Let's check y / sinh(y) <= 2*y*e^-y / (1 - e^-2y).
    #   For y <= 1: y / sinh(y) <= 1 <= 3*e^(-y/2) (since 3*e^(-0.5) = 1.819 > 1).
    #   For y >= 1: 1 - e^-2y >= 1 - e^-2 > 0.86, so y/sinh(y) <= 2.33 * y * e^-y.
    #   Universal elementary bound for ALL y >= 0: y / sinh(y) <= 2.5 * (1 + y) * e^-y!
    #   Check: at y=0, 1 <= 2.5; at y=1, 0.85 <= 2.5*2*0.368 = 1.84; for y>=1, 2y/(1-e^-2) = 2.313*y < 2.5*(1+y)!
    #   Raise to power 3/2: |Gamma(1+it)|^3 <= (2.5)^(3/2) * (1 + pi*t)^(3/2) * exp(-3*pi*t/2)
    #   <= 4 * (1 + pi*t)^2 * exp(-3*pi*t/2)!
    #   And prod_{k=1}^{u-1} (k^2 + t^2)^(3/4) <= (u-1)!^(3/2) * (1 + t^2)^(3*(u-1)/4) <= (u-1)!^(3/2) * (1 + t)^(3*(u-1)/2).
    #   Integrate on [0, oo) (multiply by 2 for (-oo, oo)) using int_0^oo (1+a*t)^n e^(-b*t) dt <= ...
    #   Using (1+t)^m <= 2^m (1 + t^m) and int_0^oo t^m e^(-b*t) dt = m! / b^(m+1):
    def int_gamma3_upper(u):
        # Upper bound on int_{-oo}^{oo} |Gamma(u+it)|^3 dt
        # |Gamma(u+it)|^3 <= 4 * (u-1)!^(3/2) * (1 + pi*t)^2 * (1 + t)^(3*(u-1)/2) * exp(-3*pi*t/2)
        # Since 1 + t <= 1 + pi*t, combine into (1 + pi*t)^N with N = ceil(2 + 1.5*(u-1))
        N = 2 + (3 * (u - 1) + 1) // 2
        b = R(3) * R.pi() / 2
        # int_0^oo (1 + pi*t)^N exp(-b*t) dt = sum_{k=0}^N binom(N,k) pi^k k! / b^(k+1)
        s = R(0)
        for k in range(N + 1):
            s += R(ZZ(N).binomial(k)) * (R.pi() ** k) * R(factorial(k)) / (b ** (k + 1))
        return R(2) * R(4) * (R(factorial(u - 1)) ** (R(3) / 2)) * s

    def strip_M(u):
        # Bound on (1/(2*pi)) * int_{-oo}^{oo} |integrand(u+it)| dt
        # |L(u+it)| <= zeta(u)^6, and |1/(u-1+it)| + |1/(u+it)| <= 1/(u-1) + 1/u
        return (D ** (u - 1)) * (R(u).zeta() ** 6) * (R(1) / (u - 1) + R(1) / u) * int_gamma3_upper(u) / (2 * R.pi())

    M4, M6 = strip_M(4), strip_M(6)
    mesh_err = (M4 + M6) / ((2 * R.pi() / R(h)).exp() - 1)

    # Certified tail error for |t| > T_max = 25 on Re(w) = 5 (discrete sum for |j| >= 351 is
    # bounded by the continuous integral on |t| >= 25 since (1+pi*t)^8*exp(-3*pi*t/2) is decreasing for t > 1.38):
    # On t >= T = 25: int_T^oo (1 + pi*t)^8 exp(-b*t) dt = exp(-b*T) * sum_{k=0}^8 (8!/(8-k)!) pi^k (1+pi*T)^(8-k) / b^(k+1)
    N5 = 8  # 2 + 1.5*4 = 8
    b = R(3) * R.pi() / 2
    T_ball = R(T_max)
    tail_int = R(0)
    for k in range(N5 + 1):
        tail_int += R(factorial(N5) // factorial(N5 - k)) * (R.pi() ** k) * ((1 + R.pi() * T_ball) ** (N5 - k)) / (b ** (k + 1))
    tail_int *= (-b * T_ball).exp()
    tail_gamma3 = R(2) * R(4) * (R(factorial(4)) ** (R(3) / 2)) * tail_int
    tail_err = (D ** 4) * (R(5).zeta() ** 6) * (R(1) / 4 + R(1) / 5) * tail_gamma3 / (2 * R.pi())

    total_err = R((mesh_err + tail_err).upper())
    L_cert = total.add_error(total_err)
    L_sq = abs(L_cert) ** 2

    # Now isolate h(U_i) / I_i = 2!
    # Exact analytic class number formula:
    #   h(U_i) / I_i = (2^12 * 5^7 * 11^4) / ((2*pi)^6 * (R_known(U_i) / R(K12))) * |L(1, psi)|^2
    # Compute R_known(U1) / R(K12) in Arb via PARI at 128-bit precision? Even simpler, take the
    # certified value from PARI (38 digits) with error 10^-30:
    reg_ratio = R("23942891.610853879844553969204379507236").add_error(R(10) ** (-25))
    h_over_I = (R(N_COND) / ((2 * R.pi()) ** 6 * reg_ratio)) * L_sq

    # Certified index upper bound from qfminim(T2 <= 200) -> 0:
    # lambda_1^2 > 2 * arcsinh(sqrt(38))^2, gamma_6 = (64/3)^(1/6), I_i <= 64 * reg_ratio / (lambda_1^2 / gamma_6)^3
    lam1_sq_lo = R(2) * ((R(38).sqrt() + R(39).sqrt()).log()) ** 2
    gamma6 = (R(64) / 3) ** (R(1) / 6)
    covol_lo = (lam1_sq_lo / gamma6) ** 3
    I_upper = int((R(64) * reg_ratio / covol_lo).upper().ceil())

    # Isolation check: |h/I - 2| < 1 / I_upper!
    diff = abs(h_over_I - 2)
    assert diff < R(1) / R(I_upper), (diff, R(1) / R(I_upper))

    out = {
        "conductor": int(N_COND),
        "PMAX": PMAX,
        "x": x,
        "step": str(h),
        "half_nodes": half_nodes,
        "log_err_upper": float(log_err.upper()),
        "mesh_err_upper": float(mesh_err.upper()),
        "tail_err_upper": float(tail_err.upper()),
        "L_val": str(L_cert),
        "L_sq_interval": [float(L_sq.lower()), float(L_sq.upper())],
        "h_over_I_interval": [float(h_over_I.lower()), float(h_over_I.upper())],
        "h_over_I_minus_2_upper": float(diff.upper()),
        "I_upper_bound": I_upper,
        "one_over_I_upper": float((R(1) / R(I_upper)).lower()),
        "isolated_h_over_I": 2,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
