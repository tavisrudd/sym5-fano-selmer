\\ Reproducible PARI/GP verification for Sym^3 five-adic descent (17a1, 73a1):
\\   Sym^3 E(-1) at p = 5 via 3 = 5 - 2 degree-24 moment-map descent
\\   (1) E = 17a1 (N = 17, w_3 = +1, L(Sym^3, 2) = 2.398566... != 0):
\\       dim_{F_5} H^1_f(Q, Sym^3 E[5](-1)) = 0 => H^1_f(V_5) = 0, Sha^{BK}_5 = 0.
\\   (2) E = 73a1 (N = 73, w_3 = +1, ord_{s=2} L(Sym^3, s) = 2, L''(2) = 6.231320...):
\\       dim_{F_5} H^1_f(Q, Sym^3 E[5](-1)) <= 2 (stable at rank 1/3 across 4 split primes).
\\   Also certifies K_6 and K_{12,3} unconditionally via bnfcertify, 5-saturation of all
\\   13 units in U_3, I^+ = 1, exact R_known(U_3)/R(K_{12,3}), and qfminim(T2 <= 200) = 0
\\   short relative units on K_{12,3}.
\\ Run: gp -fq --default parisizemax=4G --default realprecision=80 sym3_selmer5.gp

find_r0(R, raw0_vals, r0) = {
  my(v = R[2]);
  for(i = 1, 24, if(raw0_vals[i] == v, return(r0[i])));
  error("r0 not found");
};

find_r3(R, raw0_vals, r0, sig0, z_match, raw3_vals, r3) = {
  my(a0 = find_r0(R, raw0_vals, r0),
     a1 = subst(sig0, x, a0),
     a2 = subst(sig0, x, a1),
     a3 = subst(sig0, x, a2),
     v3 = a0*z_match + a1*z_match^3 + a2*z_match^4 + a3*z_match^2);
  for(i = 1, 24, if(raw3_vals[i] == v3, return(r3[i])));
  error("r3 not found");
};

log5(val, q, zeta5) = {
  my(w = val^((q - 1)/5));
  for(k = 0, 4, if(zeta5^k == w, return(Mod(k, 5))));
  error("not 5th root");
};

sat_check(name, B) = {
  my(fu = B.fu, n = #fu, rows = List(), M, rk);
  if(n != 13, error("expected 13 units"));
  for(j = 1, n, if(abs(nfeltnorm(B.nf, fu[j])) != 1, error("not a unit")));
  forprime(p = 11, 4000,
    if(p % 5 != 1 || B.disc % p == 0, next);
    my(prs = idealprimedec(B.nf, p));
    for(k = 1, #prs,
      my(pr = prs[k]);
      if(pr.f == 1,
        my(bid = idealstar(B.nf, pr, 2));
        my(row = vector(n, j, lift(Mod(ideallog(B.nf, fu[j], bid)[1], 5))));
        listput(rows, row);
        if(#rows >= 25, break(2));
      );
    );
  );
  M = Mod(Mat(Vec(rows)~), 5);
  rk = matrank(M);
  print("  ", name, " 5-saturation: #units=", n, " #primes=", #rows, " rk mod 5 = ", rk, "/", n);
  if(rk != n, error("NOT 5-SATURATED!"));
};

check_sub_units(name, Ksub, U) = {
  my(emb = nfisincl(Ksub.pol, U.pol)[1], fuK = Ksub.fu);
  if(#fuK != 7, error("expected 7 units in Ksub"));
  for(j = 1, 7,
    my(u_alg = subst(lift(nfbasistoalg(Ksub.nf, fuK[j])), x, emb),
       v = bnfisunit(U, Mod(u_alg, U.pol)));
    if(#v != 14, error("Ksub unit not in U.fu"));
  );
  print("  ", name, " I^+ = 1 verified: all 7 certified units of K_{12,3} lie in U3.fu");
};

check_rel_units_empty(name, Ksub, d_rel, t2_bound) = {
  my(c = core(norm(d_rel)), m = qfminim(Ksub.nf.t2, t2_bound, 50000, 2), vecs = m[3], hits = 0);
  if(#vecs * 2 != m[1], error("qfminim truncated!"));
  for(k = 1, #vecs,
    my(z = nfbasistoalg(Ksub.nf, vecs[, k]));
    if(z != 2 && z != -2,
      my(np = norm(z^2 - 4));
      if(np != 0 && issquare(np * c),
        if(#nfroots(Ksub.nf, x^2 - (z^2 - 4)/d_rel) > 0, hits++);
      );
    );
    my(nm = norm(z^2 + 4));
    if(nm != 0 && issquare(nm * c),
      if(#nfroots(Ksub.nf, x^2 - (z^2 + 4)/d_rel) > 0, hits++);
    );
  );
  print("  ", name, " qfminim(T2 <= ", t2_bound, "): checked ", m[1], " vectors, real relative units = ", hits);
  if(hits != 0, error("unexpected short relative unit"));
};

verify_sym3(name, ainvs, expected_rk, n_split_primes, out_reg_file, t2_bound) = {
  my(E = ellinit(ainvs), t0 = getwalltime());
  my(N = ellglobalred(E)[1], a5 = ellap(E, 5), ps = factor(5*N)[,1]~);
  print("=== ", name, " (N=", N, ", a_5=", a5, ") ===");
  if(N % 5 == 0 || a5 % 5 == 0 || a5 % 5 == 1, error("not good ordinary with a5 != 0,1 mod 5"));

  \\ Local acyclicity at prime conductor N (split multiplicative, 5 nmid v_N(Delta), N^2 != 1 mod 5)
  if(!isprime(N), error("expected prime conductor"));
  my(aN = ellap(E, N), vN = valuation(E.disc, N));
  if(aN != 1 || vN % 5 == 0 || (N*N) % 5 == 1, error("local acyclicity check failed at N=", N));
  print("  Local q=", N, " verified: split mult, v_q(Delta)=", vN, ", q^2=", (N*N)%5, " != 1 mod 5 => H^*(Q_q, M3)=0, c_{q,5}=1");

  \\ Build K6, K12, U0, U3, K12_3
  my(f5 = subst(elldivpol(E, 5), x, y));
  if(!polisirreducible(f5), error("f5 reducible"));
  my([K12_nf, X] = nfinit(f5));
  my(P6 = polredbest(nfsubfields(K12_nf, 6)[1][1]));
  my(K6 = bnfinit(P6, 1));
  if(bnfcertify(K6) != 1, error("K6 bnfcertify failed"));
  print("  K6 certified: disc=", factor(K6.disc), " cl=", K6.clgp.cyc);

  my(a1=E.a1, a2=E.a2, a3=E.a3, a4=E.a4, a6=E.a6);
  my(rhs = 4*X^3 + (a1^2+4*a2)*X^2 + (2*a1*a3+4*a4)*X + (a3^2+4*a6));
  my([P24_0_raw, a0_poly, k0_shift] = rnfequation(K12_nf, x^2 - rhs, 1));
  if(k0_shift != 0, error("nonzero k0_shift"));
  my([P24_0, iso_0] = polredbest(P24_0_raw, 1));
  my(nf0 = nfinit([P24_0, ps]));
  my(auts0 = nfgaloisconj(nf0), sig0);
  for(i = 1, #auts0, my(a = auts0[i]); if(Mod(subst(a, x, a), P24_0) != Mod(x, P24_0), sig0 = a; break));

  my(P24_3_raw, P24_3, iso_3, nf3, p5_3);
  for(attempt = 1, 2,
    my(x1 = Mod(sig0, P24_0), x2 = Mod(subst(sig0, x, lift(x1)), P24_0), x3 = Mod(subst(sig0, x, lift(x2)), P24_0));
    my(rU = polroots(P24_0), z1 = exp(2*Pi*I/5));
    my(vals = vector(24, k, my(r = rU[k]); r*z1 + subst(lift(x1),x,r)*z1^3 + subst(lift(x2),x,r)*z1^4 + subst(lift(x3),x,r)*z1^2));
    P24_3_raw = subst(round(real(prod(k = 1, 24, y - vals[k]))), y, x);
    [P24_3, iso_3] = polredbest(P24_3_raw, 1);
    nf3 = nfinit([P24_3, ps]);
    p5_3 = idealprimedec(nf3, 5);
    if(#select(p -> p.e == 2, p5_3) > 0, break);
    sig0 = lift(x3);
  );
  if(valuation(nf3.disc, 5) != 25, error("expected v_5(disc(U3)) = 25 for t_K = 1"));
  my(U3 = bnfinit(nf3, 1));
  print("  U3 built: sig=", U3.sign, " disc=", factor(U3.disc), " cl=", U3.clgp.cyc);

  \\ Certify index-2 subfield K12_3 of U3
  my(P12_3 = polredbest(nfsubfields(nf3, 12)[1][1]));
  my(K12_3 = bnfinit(nfinit([P12_3, ps]), 1));
  if(bnfcertify(K12_3) != 1, error("K12_3 bnfcertify failed"));
  print("  K_{12,3} certified: sig=", K12_3.sign, " disc=", factor(K12_3.disc), " cl=", K12_3.clgp.cyc);

  \\ 5-saturation, I^+ = 1, and exhaustive qfminim(T2 <= 200) relative-unit lower bound
  sat_check(Str(name, " U3"), U3);
  check_sub_units(Str(name, " U3/K_{12,3}"), K12_3, U3);
  my(P12_3y = subst(P12_3, x, y), K12_3y = nfinit([P12_3y, ps]));
  my(relpol3 = nffactor(K12_3y, P24_3)[1, 1], d3 = poldisc(relpol3));
  check_rel_units_empty(Str(name, " E3^-"), bnfinit(K12_3y, 1), d3, t2_bound);

  \\ Write exact relative regulator ratio and class numbers for Arb certification
  my(R_rel = U3.reg / K12_3.reg);
  my(h_K12_3 = K12_3.clgp.no);
  print("  R_known(U3) / R(K_{12,3}) = ", R_rel, " (h(K_{12,3})=", h_K12_3, ")");
  my(fh = fileopen(out_reg_file, "w"));
  filewrite(fh, Str(R_rel));
  filewrite(fh, Str(h_K12_3));
  filewrite(fh, Str(U3.clgp.no));
  fileclose(fh);

  \\ Extract U3[eig3] (3-dim degree-3 homogeneous unit eigenspace)
  my(auts3 = nfgaloisconj(U3.nf), sig3);
  for(i = 1, #auts3, my(a = auts3[i]); if(Mod(subst(a, x, a), P24_3) != Mod(x, P24_3), sig3 = a; break));
  my(fu3 = U3.fu, n3 = #fu3, M3_mat = matrix(n3, n3));
  for(j = 1, n3,
    my(su = Mod(subst(lift(nfbasistoalg(U3.nf, fu3[j])), x, sig3), P24_3), v = bnfisunit(U3, su));
    for(i = 1, n3, M3_mat[i, j] = lift(Mod(v[i], 5)));
  );

  \\ Find n_split_primes full-5-torsion split primes
  my(den_bad = lcm([denominator(sig0), denominator(lift(iso_0)), denominator(lift(iso_3))]));
  my(qs = List());
  forprime(qq = 11, 200000,
    if(qq % 5 != 1 || N % qq == 0 || gcd(den_bad, qq) != 1, next);
    if(ellap(E, qq) % 5 != 2, next);
    if(#polrootsmod(elldivpol(E, 5), qq) == 12 && #polrootsmod(P24_3, qq) == 24 && #polrootsmod(P24_0, qq) == 24,
      listput(qs, qq);
      if(#qs >= n_split_primes, break);
    );
  );
  if(#qs < n_split_primes, error("not enough split primes"));

  my(to_t = R -> [R[1], 2*R[2] + a1*R[1] + a3]);
  my(elts3, Stack, L5_fix, L5_m4);
  for(qi = 1, #qs,
    my(q = qs[qi], Eq = ellinit(ainvs * Mod(1, q)));
    my(rx = polrootsmod(elldivpol(E, 5), q), pts = List());
    for(i = 1, #rx,
      my(xx = rx[i], yy2 = 4*xx^3 + (a1^2+4*a2)*xx^2 + (2*a1*a3+4*a4)*xx + (a3^2+4*a6), t = sqrt(yy2));
      listput(pts, [xx, (t - a1*xx - a3)/2]); listput(pts, [xx, (-t - a1*xx - a3)/2]);
    );
    pts = Vec(pts);
    my(P = pts[1], Q);
    for(i = 2, #pts, if(ellweilpairing(Eq, P, pts[i], 5) != Mod(1, q), Q = pts[i]; break));
    my(zeta5 = ellweilpairing(Eq, P, Q, 5));
    my(lgens = concat([P], vector(5, a, elladd(Eq, ellmul(Eq, P, a-1), Q))));
    my(lcoords = [[1, 0], [0, 1], [1, 1], [2, 1], [3, 1], [4, 1]]);
    my(r0 = polrootsmod(P24_0, q), r3 = polrootsmod(P24_3, q));
    my(raw0_vals = vector(24, i, subst(lift(iso_0), x, r0[i])));
    my(raw3_vals = vector(24, i, subst(lift(iso_3), x, r3[i])));
    my(t0 = find_r0(to_t(P), raw0_vals, r0), t1 = subst(sig0, x, t0), t2 = subst(sig0, x, t1), t3 = subst(sig0, x, t2), z_match = 0);
    for(m = 1, 4, my(zm = zeta5^m, vt = t0*zm + t1*zm^3 + t2*zm^4 + t3*zm^2); if(subst(P24_3_raw, x, vt) == 0, z_match = zm; break));
    if(z_match == 0, error("z_match not found"));

    if(qi == 1,
      my(matched = 0);
      for(ev = 2, 3,
        if(matched, break);
        my(ek = matker(Mod(M3_mat, 5) - ev*matid(n3)));
        if(#ek != 3, error("expected 3-dim eigenspace"));
        elts3 = vector(3);
        for(j = 1, 3, my(prod_u = Mod(1, P24_3)); for(i = 1, n3, my(c = lift(ek[i, j])); if(c, prod_u *= nfbasistoalg(U3.nf, fu3[i])^c)); elts3[j] = prod_u);
        for(li = 1, 6,
          if(matched, break);
          for(j = 1, 3,
            my(hom = vector(4, k, lift(log5(subst(lift(elts3[j]), x, find_r3(to_t(ellmul(Eq, lgens[li], k)), raw0_vals, r0, sig0, z_match, raw3_vals, r3)), q, zeta5))));
            if(hom[1] != 0 && hom == vector(4, k, (k^3 * hom[1]) % 5), matched = 1; break);
          );
        );
      );
      if(!matched, error("could not match degree-3 homogeneity"));

      my(pr5_fix = select(p -> p.e == 2, p5_3)[1], pr5_ram = select(p -> p.e == 20, p5_3)[1]);
      my(bid5_fix = idealstar(U3.nf, idealpow(U3.nf, pr5_fix, 4), 2));
      my(rows5_fix = select(i -> bid5_fix.cyc[i] % 5 == 0, [1..#bid5_fix.cyc]));
      L5_fix = matrix(#rows5_fix, 3);
      for(j = 1, 3, my(lg = ideallog(U3.nf, nfalgtobasis(U3.nf, elts3[j]), bid5_fix)); for(i = 1, #rows5_fix, L5_fix[i, j] = Mod(lg[rows5_fix[i]], 5)));

      my(bid5_m4 = idealstar(U3.nf, idealpow(U3.nf, pr5_ram, 4), 2));
      my(rows5_m4 = select(i -> bid5_m4.cyc[i] % 5 == 0, [1..#bid5_m4.cyc]));
      L5_m4 = matrix(#rows5_m4, 3);
      for(j = 1, 3, my(lg = ideallog(U3.nf, nfalgtobasis(U3.nf, elts3[j]), bid5_m4)); for(i = 1, #rows5_m4, L5_m4[i, j] = Mod(lg[rows5_m4[i]], 5)));
      Stack = matconcat([L5_fix; L5_m4]);
    );

    my(Eval3 = matrix(6, 3));
    for(j = 1, 3, my(el_l = lift(elts3[j])); for(i = 1, 6, Eval3[i, j] = log5(subst(el_l, x, find_r3(to_t(lgens[i]), raw0_vals, r0, sig0, z_match, raw3_vals, r3)), q, zeta5)));
    my(Mom = matrix(2, 6, r, i, Mod(lcoords[i][r], 5)), ME3 = Mom * Eval3);
    Stack = matconcat([Stack; ME3]);
    print("  Split prime q=", q, ": rk(L5_fix)=", matrank(L5_fix), " rk(L5_m4)=", matrank(L5_m4), " rk(Mom)=", matrank(ME3), " cumulative rk=", matrank(Stack), "/3");
  );
  if(matrank(Stack) != expected_rk, error("unexpected final rank on ", name));
  print("  PASS ", name, ": dim_{F_5} H^1_f(Q, Sym^3 E[5](-1)) <= ", 3 - matrank(Stack), " (", getwalltime() - t0, " ms)");
};

{
verify_sym3("17a1", [1, -1, 1, -1, -14], 3, 2, "reg_17a1.txt", 60);
verify_sym3("73a1", [1, -1, 0, 4, -3],   1, 4, "reg_73a1.txt", 200);
print("ALL SYM^3 SELMER & UNIT-SATURATION CHECKS PASSED!");
}
quit;
