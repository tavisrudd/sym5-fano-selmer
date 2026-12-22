\\ Compute exact Euler-factor table for L_{K_5}(s, psi) (verified against bnr lfunan through 200),
\\ then stream all primes p <= 10,000,000 and bin Taylor moments of log L_p(p^-w, psi)
\\ for certified Arb quadrature at Re(w) = 5.
\\ Run: gp -fq -s 512M hecke5_moments.gp

\\ Given (tr, det) mod 5 and scalar flag (0 or 1), return [c1_re, c1_im, c2_re, c2_im, c3_re, c3_im]
\\ where -log L_p(T, psi) = sum_{k>=1} (c_k / k) * T^k, i.e. c_k = sum_{j=1}^6 alpha_j^k (power sums).
\\ Actually return the polynomial L_p(T, psi)^-1 in Z[i][T]!
orbit_factor(tr, det, is_scalar) = {
  my(A, v, orb, seen, x0, y0, cx, cy, len, a, D, exp4, fac, mult, p_list);
  \\ Build 2x2 matrix mod 5
  if(is_scalar,
    \\ tr = 2*s mod 5 => s = 3*tr mod 5
    my(s = (3*tr) % 5);
    A = [s, 0; 0, s];
  ,
    A = [0, (-det)%5; 1, tr%5];
  );
  \\ 6 lines of P^1(F_5): [1,0], [0,1], [1,1], [1,2], [1,3], [1,4]
  my(lines = [[1,0],[0,1],[1,1],[1,2],[1,3],[1,4]]);
  seen = vector(6, i, 0);
  fac = 1;
  \\ Character chi_1' = a^-1 * D^2 with 2 -> I (or -I; we match sign to bnr char!)
  \\ Discrete log base 2 in F_5^*: 1->0, 2->1, 4->2, 3->3
  my(dlog = [0, 1, 3, 2]);
  for(idx = 1, 6,
    if(seen[idx], next);
    my(cur = idx, vec = lines[idx], r = 0);
    while(1,
      seen[cur] = 1;
      r++;
      my(nx = (A[1,1]*vec[1] + A[1,2]*vec[2]) % 5,
         ny = (A[2,1]*vec[1] + A[2,2]*vec[2]) % 5);
      vec = [nx, ny];
      \\ Find which line vec lies on
      my(nxt = 0, scale = 0);
      for(j = 1, 6,
        if((nx*lines[j][2] - ny*lines[j][1]) % 5 == 0,
          nxt = j;
          if(lines[j][1] != 0, scale = (nx * lift(Mod(lines[j][1],5)^-1)) % 5,
                               scale = (ny * lift(Mod(lines[j][2],5)^-1)) % 5);
          break;
        );
      );
      cur = nxt;
      if(cur == idx,
        \\ Eigenvalue a of A^r on lines[idx]:
        a = scale;
        \\ Wait: need exact eigenvalue of A^r! Since we didn't rescale vec during the loop,
        \\ vec IS A^r * lines[idx], so `scale` IS the exact eigenvalue a!
        D = lift(Mod(det, 5)^r);
        my(val = (lift(Mod(a, 5)^-1) * D * D) % 5);
        exp4 = dlog[val];
        fac *= (1 - I^exp4 * T^r);
        break;
      );
    );
  );
  fac;
};

{
E = ellinit([0, -1, 0, -77, 289]);
f5 = subst(elldivpol(E, 5), x, y);
[K12_nf, X] = nfinit(f5);
P6 = polredbest(nfsubfields(K12_nf, 6)[1][1]);
K6 = bnfinit(P6, 1);
rhs = X^3 - X^2 - 77*X + 289;
P24_1 = polredbest(rnfequation(K12_nf, x^2 - 5*rhs));
U1 = nfinit(P24_1);
relpol = nffactor(K6.nf, U1.pol)[1, 1];
cond = rnfconductor(K6, relpol);
bnr = cond[2]; H = cond[3];
chars = bnrchar(bnr, H);
for(i=1, #chars, if(charorder(bnr, chars[i]) == 4, chi = chars[i]; break));
L = lfuncreate([bnr, chi]);
an = lfunan(L, 200);

\\ Check sign convention (I vs -I) at p=3:
f3 = orbit_factor(ellap(E, 3) % 5, 3 % 5, 0);
c1_3 = -polcoeff(f3, 1, T);
conj_flag = if(c1_3 == an[3], 0, if(conj(c1_3) == an[3], 1, error("mismatch at p=3")));
print("Verified sign convention: conj_flag = ", conj_flag, " (a_3 = ", an[3], ")");

\\ Verify EVERY prime p <= 200 (and p^2 <= 200) against PARI's bnr lfunan!
P6x = subst(P6, y, x);
forprime(p = 2, 200,
  my(fac);
  if(p == 2 || p == 5, fac = 1,
  if(p == 11, fac = (1 - T)^2,
    my(tr = ellap(E, p) % 5, det = p % 5, is_sc = 0);
    if((tr*tr - 4*det) % 5 == 0,
      is_sc = (poldegree(gcd(Mod(Mod(1,p)*x, P6x*Mod(1,p))^p - x, P6x*Mod(1,p))) == 6);
    );
    fac = orbit_factor(tr, det, is_sc);
    if(conj_flag, fac = conj(fac));
  ));
  \\ Check coefficient of T and T^2 in 1/fac against an[p] and an[p^2]
  my(ser = 1 / (fac + O(T^3)));
  if(polcoeff(ser, 1) != an[p], error("mismatch at p=", p));
  if(p*p <= 200 && polcoeff(ser, 2) != an[p*p], error("mismatch at p^2=", p*p));
);
print("VERIFIED: 100% match with bnr lfunan(L, 200) for all p <= 200 and p^2 <= 200!");

\\ Precompute power-sum traces c_k (k=1..6) for all (tr, det, is_sc) codes:
\\ code = tr + 5*(det-1) + 20*is_sc (0..39), plus 40 for p=2,5 and 41 for p=11
KMAX = 6;
T_re = matrix(42, KMAX);
T_im = matrix(42, KMAX);
for(code = 0, 41,
  my(fac);
  if(code == 40, fac = 1,
  if(code == 41, fac = (1 - T)^2,
    my(is_sc = code \ 20, rem = code % 20, tr = rem % 5, det = (rem \ 5) + 1);
    if(is_sc && (tr*tr - 4*det) % 5 != 0, fac = 1,
      fac = orbit_factor(tr, det, is_sc);
      if(conj_flag, fac = conj(fac));
    );
  ));
  \\ -log(fac) = sum_{k>=1} (c_k / k) T^k
  my(lg = -log(fac + O(T^(KMAX+1))));
  for(k = 1, KMAX,
    my(ck = k * polcoeff(lg, k));
    T_re[code+1, k] = real(ck);
    T_im[code+1, k] = imag(ck);
  );
);

\\ Stream all primes p <= PMAX = 10,000,000 and accumulate binned Taylor moments of log L_p(p^-(5+it)).
\\ Uniform log-bins: bin width B = 1/32 in log(p), centers u_b = (b + 0.5)/32.
\\ Order M = 14 in (log p - u_b)^m / m! -> max |delta| <= 1/64, (25/64)^15 / 15! < 10^-18.
PMAX = 10000000;
NBINS = 520;
MORD = 14;
\\ Include k=1 for all p in (200, PMAX] and k=2 for p in (200, 2000].
Mom_re = matrix(NBINS, MORD+1);
Mom_im = matrix(NBINS, MORD+1);
disc6 = abs(poldisc(P6x));
\\ Exact small-prime product (p <= 200) is computed directly in Arb; bin only p in (200, PMAX].
t0 = getwalltime();
cnt = 0;
forprime(p = 201, PMAX,
  cnt++;
  my(tr = ellap(E, p) % 5, det = p % 5, is_sc = 0, code);
  if((tr*tr - 4*det) % 5 == 0 && disc6 % p != 0,
    is_sc = (poldegree(gcd(Mod(Mod(1,p)*x, P6x*Mod(1,p))^p - x, P6x*Mod(1,p))) == 6);
  );
  code = tr + 5*(det - 1) + 20*is_sc;
  my(lp = log(p), b = floor(lp * 32), uc = (b + 0.5) / 32.0, dl = lp - uc);
  \\ k = 1 contribution: (T_re[code+1,1] + i T_im[code+1,1]) * p^-5 * exp(-i*t*lp)
  my(w = p^(-5.0), cre = T_re[code+1, 1] * w, cim = T_im[code+1, 1] * w, pw = 1.0);
  for(m = 0, MORD,
    Mom_re[b+1, m+1] += cre * pw;
    Mom_im[b+1, m+1] += cim * pw;
    pw *= dl / (m + 1);
  );
  \\ k = 2 contribution for p <= 2000 (for p > 2000, p^-10 < 10^-33!)
  if(p <= 2000,
    my(w2 = p^(-10.0) / 2.0, cre2 = T_re[code+1, 2] * w2, cim2 = T_im[code+1, 2] * w2,
       lp2 = 2*lp, b2 = floor(lp2 * 32), uc2 = (b2 + 0.5)/32.0, dl2 = lp2 - uc2, pw2 = 1.0);
    for(m = 0, MORD,
      Mom_re[b2+1, m+1] += cre2 * pw2;
      Mom_im[b2+1, m+1] += cim2 * pw2;
      pw2 *= dl2 / (m + 1);
    );
  );
);
print("Streamed ", cnt, " primes (201..", PMAX, ") in ", getwalltime() - t0, " ms");

\\ Write moments to hecke5_moments.txt
f = fileopen("hecke5_moments.txt", "w");
for(b = 0, NBINS-1,
  my(nz = 0);
  for(m = 0, MORD, if(Mom_re[b+1, m+1] != 0 || Mom_im[b+1, m+1] != 0, nz = 1; break));
  if(nz,
    my(line = Str(b));
    for(m = 0, MORD,
      line = Str(line, " ", Mom_re[b+1, m+1], " ", Mom_im[b+1, m+1]);
    );
    filewrite(f, line);
  );
);
fileclose(f);
print("Wrote hecke5_moments.txt");
}
quit;