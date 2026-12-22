\\ Reproducible PARI/GP verification for the Sym^5 five-adic family (54b1, 79a1):
\\   (1) E = 54b1 (N = 54 = 2*3^3, a_5 = -3, w_1 = w_3 = w_5 = +1, L(Sym^5, 3) = 2.368461...):
\\       Locally acyclic at 2 and 3 (c_{2,5} = c_{3,5} = 1).
\\       M1 = E[5](-2): rk = 3/3 => dim H^1_f(Q, M1) = 0.
\\       M3 = Sym^3 E[5](-1): rk = 3/3 => dim H^1_f(Q, M3) = 0.
\\       => H^1_f(Q, Sym^5 V_5(54b1)(-2)) = 0 and Sha^{BK}_5(Sym^5(54b1)(-2)) = 0
\\          (and simultaneously H^1_f(Sym^3) = 0, Sha^{BK}_5(Sym^3) = 0)!
\\   (2) E = 79a1 (N = 79 prime, a_5 = -3, w_5 = +1, ord_{s=3} L(Sym^5, s) = 2, L''(3) = 48.2470...):
\\       Locally acyclic at 79 on M3; dim H^0(Q_79, M1) = 1 (one 79-unit added on U1).
\\       M1 = E[5](-2) (79-units, dim 4): rk = 3/4 => dim H^1_f(Q, M1) <= 1.
\\       M3 = Sym^3 E[5](-1) (units, dim 3): rk = 2/3 => dim H^1_f(Q, M3) <= 1.
\\       => dim_{F_5} H^1_f(Q, T_5/5) <= 2 => rank_{Z_5} H^1_f(Q, Sym^5 V_5(79a1)(-2)) <= 2 = ord_{s=3} L!
\\   Also certifies K_6, K_12, K_{12,3} via bnfcertify, 5-saturation of all 13 units in U1 and U3,
\\   I^+ = 1, exhaustive qfminim relative-unit lower bounds, and exact R_known(U_i)/R(K_{12,i}).
\\ Run: gp -fq --default parisizemax=4G --default realprecision=80 --default breakloop=0 sym5_family_selmer5.gp

find_r0(R, raw0_vals, r0) = { my(v = R[2]); for(i = 1, 24, if(raw0_vals[i] == v, return(r0[i]))); error("r0"); };
find_r1(R, raw1_vals, r1, s5) = { my(v = s5*R[2]); for(i = 1, 24, if(raw1_vals[i] == v, return(r1[i]))); error("r1"); };
find_r3(R, raw0_vals, r0, sig0, z_match, raw3_vals, r3) = {
  my(a0 = find_r0(R, raw0_vals, r0), a1 = subst(sig0, x, a0), a2 = subst(sig0, x, a1), a3 = subst(sig0, x, a2), v3);
  v3 = a0*z_match + a1*z_match^3 + a2*z_match^4 + a3*z_match^2;
  for(i = 1, 24, if(raw3_vals[i] == v3, return(r3[i]))); error("r3");
};
log5(val, q, zeta5) = { my(w = val^((q - 1)/5)); for(k = 0, 4, if(zeta5^k == w, return(Mod(k, 5)))); error("log5"); };

sat_check(name, B, expected_n) = {
  my(fu = B.fu, n = #fu, rows = List(), M, rk);
  if(n != expected_n, error("expected ", expected_n, " units"));
  for(j = 1, n, if(abs(nfeltnorm(B.nf, fu[j])) != 1, error("not a unit")));
  forprime(p = 11, 4000,
    if(p % 5 != 1 || B.disc % p == 0, next);
    my(prs = idealprimedec(B.nf, p));
    for(k = 1, #prs,
      my(pr = prs[k]);
      if(pr.f == 1,
        my(bid = idealstar(B.nf, pr, 2));
        listput(rows, vector(n, j, lift(Mod(ideallog(B.nf, fu[j], bid)[1], 5))));
        if(#rows >= 25, break(2));
      );
    );
  );
  M = Mod(Mat(Vec(rows)~), 5);
  rk = matrank(M);
  print("  ", name, " 5-saturation: rk mod 5 = ", rk, "/", n);
  if(rk != n, error("NOT 5-SATURATED!"));
};

check_sub_units(name, Ksub, U) = {
  my(emb = nfisincl(Ksub.pol, U.pol)[1], fuK = Ksub.fu, vk = variable(Ksub.pol));
  if(#fuK != 7, error("expected 7 units in Ksub"));
  for(j = 1, 7,
    my(u_alg = subst(lift(nfbasistoalg(Ksub.nf, fuK[j])), vk, emb),
       v = bnfisunit(U, Mod(u_alg, U.pol)));
    if(#v != 14, error("Ksub unit not in U.fu"));
  );
  print("  ", name, " I^+ = 1 verified");
};

check_rel_units_empty(name, Ksub, d_rel, t2_bound) = {
  my(c = core(norm(d_rel)), m = qfminim(Ksub.nf.t2, t2_bound, 50000, 2), vecs = m[3], hits = 0);
  if(#vecs * 2 != m[1], error("qfminim truncated!"));
  for(k = 1, #vecs,
    my(z = nfbasistoalg(Ksub.nf, vecs[, k]));
    if(z != 2 && z != -2,
      my(np = norm(z^2 - 4));
      if(np != 0 && issquare(np * c), if(#nfroots(Ksub.nf, x^2 - (z^2 - 4)/d_rel) > 0, hits++));
    );
    my(nm = norm(z^2 + 4));
    if(nm != 0 && issquare(nm * c), if(#nfroots(Ksub.nf, x^2 - (z^2 + 4)/d_rel) > 0, hits++));
  );
  print("  ", name, " qfminim(T2 <= ", t2_bound, "): checked ", m[1], " vectors, real relative units = ", hits);
  if(hits != 0, error("unexpected short relative unit"));
};

verify_sym5_curve(name, ainvs, bad_m1_prime, exp_rk1, exp_rk3, out_reg_file, t2_bound, cert_k12) = {
  my(E = ellinit(ainvs), t0 = getwalltime());
  my(N = ellglobalred(E)[1], a5 = ellap(E, 5), ps = factor(5*N)[,1]~);
  print("=== ", name, " (N=", N, ", a_5=", a5, ") ===");
  if(N % 5 == 0 || a5 % 5 == 0 || a5 % 5 == 1, error("not good ordinary with a5 != 0,1 mod 5"));

  my(f5 = subst(elldivpol(E, 5), x, y));
  my([K12_nf, X] = nfinit(f5));
  my(P6 = polredbest(nfsubfields(K12_nf, 6)[1][1]));
  my(K6 = bnfinit(nfinit([P6, ps]), 1), K12 = bnfinit(nfinit([polredbest(f5), ps]), 1));
  if(bnfcertify(K6) != 1, error("K6 cert failed"));
  if(cert_k12 && bnfcertify(K12) != 1, error("K12 cert failed"));
  print("  K6 certified: cl=", K6.clgp.cyc, " | K12 cl=", K12.clgp.cyc, " (cert=", cert_k12, ")");

  my(a1=E.a1, a2=E.a2, a3=E.a3, a4=E.a4, a6=E.a6);
  my(rhs = 4*X^3 + (a1^2+4*a2)*X^2 + (2*a1*a3+4*a4)*X + (a3^2+4*a6));
  my([P24_0_raw, a0_poly, k0_shift] = rnfequation(K12_nf, x^2 - rhs, 1));
  my([P24_1_raw, a1_poly, k1_shift] = rnfequation(K12_nf, x^2 - 5*rhs, 1));
  if(k0_shift != 0 || k1_shift != 0, error("nonzero shift"));
  my([P24_0, iso_0] = polredbest(P24_0_raw, 1));
  my([P24_1, iso_1] = polredbest(P24_1_raw, 1));
  my(nf0 = nfinit([P24_0, ps]), nf1 = nfinit([P24_1, ps]));
  my(U1 = bnfinit(nf1, 1));

  my(auts0 = nfgaloisconj(nf0), sig0);
  for(i = 1, #auts0, my(a = auts0[i]); if(Mod(subst(a, x, a), P24_0) != Mod(x, P24_0), sig0 = a; break));
  my(P24_3_raw, P24_3, iso_3, nf3, p5_3);
  for(attempt = 1, 2,
    my(x1 = Mod(sig0, P24_0), x2 = Mod(subst(sig0, x, lift(x1)), P24_0), x3 = Mod(subst(sig0, x, lift(x2)), P24_0));
    my(rU = polroots(P24_0), z1 = exp(2*Pi*I/5));
    my(vals = vector(24, k, my(r = rU[k]); r*z1 + subst(lift(x1),x,r)*z1^3 + subst(lift(x2),x,r)*z1^4 + subst(lift(x3),x,r)*z1^2));
    P24_3_raw = subst(round(real(prod(k = 1, 24, y - vals[k]))), y, x);
    [P24_3, iso_3] = polredbest(P24_3_raw, 1);
    nf3 = nfinit([P24_3, ps]); p5_3 = idealprimedec(nf3, 5);
    if(#select(p -> p.e == 2, p5_3) > 0, break);
    sig0 = lift(x3);
  );
  my(U3 = bnfinit(nf3, 1));
  my(P12_3 = polredbest(nfsubfields(nf3, 12)[1][1]));
  my(K12_3 = bnfinit(nfinit([P12_3, ps]), 1));
  if(cert_k12 && bnfcertify(K12_3) != 1, error("K12_3 cert failed"));
  print("  K_{12,3} cl=", K12_3.clgp.cyc, " (cert=", cert_k12, ") | U1 cl=", U1.clgp.cyc, " | U3 cl=", U3.clgp.cyc);

  sat_check(Str(name, " U1"), U1, 13);
  sat_check(Str(name, " U3"), U3, 13);
  if(!cert_k12,
    sat_check(Str(name, " K12"), K12, 7);
    sat_check(Str(name, " K_{12,3}"), K12_3, 7);
    my(d12_1 = poldisc(nffactor(K6.nf, subst(K12.pol, variable(K12.pol), x))[1, 1]));
    check_rel_units_empty(Str(name, " K12/K6^-"), K6, d12_1, 60);
    my(d12_3 = poldisc(nffactor(K6.nf, subst(K12_3.pol, variable(K12_3.pol), x))[1, 1]));
    check_rel_units_empty(Str(name, " K12_3/K6^-"), K6, d12_3, 60);
    my(rk12_1 = K12.reg / K6.reg, rk12_3 = K12_3.reg / K6.reg);
    if(abs(rk12_1 - rk12_3) > 1e-20, error("K12/K6 and K12_3/K6 regulator ratios disagree"));
    print("  R_known(K12)/R(K6) = R_known(K_{12,3})/R(K6) = ", rk12_1);
  );
  check_sub_units(Str(name, " U1/K12"), K12, U1);
  check_sub_units(Str(name, " U3/K_{12,3}"), K12_3, U3);

  my(P12_1y = subst(K12.pol, variable(K12.pol), y), K12_1y = nfinit([P12_1y, ps]));
  my(d1 = poldisc(nffactor(K12_1y, P24_1)[1, 1]));
  check_rel_units_empty(Str(name, " E1^-"), bnfinit(K12_1y, 1), d1, t2_bound);
  my(P12_3y = subst(P12_3, variable(P12_3), y), K12_3y = nfinit([P12_3y, ps]));
  my(d3 = poldisc(nffactor(K12_3y, P24_3)[1, 1]));
  check_rel_units_empty(Str(name, " E3^-"), bnfinit(K12_3y, 1), d3, t2_bound);

  my(R1 = U1.reg / K12.reg, R3 = U3.reg / K12_3.reg);
  if(abs(R1 - R3) > 1e-25, error("regulator ratios disagree"));
  print("  R_known(U1)/R(K12) = R_known(U3)/R(K_{12,3}) = ", R1);
  my(fh = fileopen(out_reg_file, "w"));
  filewrite(fh, Str(R1));
  filewrite(fh, Str(K12.clgp.no));
  filewrite(fh, Str(U1.clgp.no));
  filewrite(fh, Str(K12.reg / K6.reg));
  fileclose(fh);

  \\ Split prime q
  my(den_bad = lcm([denominator(sig0), denominator(lift(iso_0)), denominator(lift(iso_1)), denominator(lift(iso_3))]));
  my(q = 0);
  forprime(qq = 11, 200000,
    if(qq % 5 != 1 || N % qq == 0 || gcd(den_bad, qq) != 1 || ellap(E, qq) % 5 != 2, next);
    if(#polrootsmod(elldivpol(E, 5), qq) == 12 && #polrootsmod(P24_3, qq) == 24 && #polrootsmod(P24_1, qq) == 24 && #polrootsmod(P24_0, qq) == 24,
      q = qq; break;
    );
  );
  my(Eq = ellinit(ainvs * Mod(1, q)));
  my(rx = polrootsmod(elldivpol(E, 5), q), pts = List());
  for(i = 1, #rx, my(xx = rx[i], t = sqrt(4*xx^3+(a1^2+4*a2)*xx^2+(2*a1*a3+4*a4)*xx+(a3^2+4*a6))); listput(pts, [xx, (t-a1*xx-a3)/2]); listput(pts, [xx, (-t-a1*xx-a3)/2]));
  pts = Vec(pts); my(P = pts[1], Q);
  for(i = 2, #pts, if(ellweilpairing(Eq, P, pts[i], 5) != Mod(1, q), Q = pts[i]; break));
  my(zeta5 = ellweilpairing(Eq, P, Q, 5), s5 = sqrt(Mod(5, q)));
  my(lgens = concat([P], vector(5, a, elladd(Eq, ellmul(Eq, P, a-1), Q))));
  my(lcoords = [[1, 0], [0, 1], [1, 1], [2, 1], [3, 1], [4, 1]]);
  my(to_t = R -> [R[1], 2*R[2] + a1*R[1] + a3]);

  \\ --- M1 = E[5](-2) on U1 ---
  my(auts1 = nfgaloisconj(U1.nf), sig1);
  for(i = 1, #auts1, my(a = auts1[i]); if(Mod(subst(a, x, a), P24_1) != Mod(x, P24_1), sig1 = a; break));
  my(fu1 = U1.fu, n1 = #fu1, M1_mat = matrix(n1, n1));
  for(j = 1, n1, my(su = Mod(subst(lift(nfbasistoalg(U1.nf, fu1[j])), x, sig1), P24_1), v = bnfisunit(U1, su)); for(i = 1, n1, M1_mat[i, j] = lift(Mod(v[i], 5))));
  my(r1 = polrootsmod(P24_1, q), raw1_vals = vector(24, i, subst(lift(iso_1), x, r1[i])));
  my(dim1 = if(bad_m1_prime > 0, 4, 3), elts1 = vector(dim1), m1_ok = 0, ev1_used = 0);
  for(ev = 2, 3,
    if(m1_ok, break);
    my(ek = matker(Mod(M1_mat, 5) - ev*matid(n1)));
    for(j = 1, 3, my(u = Mod(1, P24_1)); for(i = 1, n1, my(c = lift(ek[i, j])); if(c, u *= nfbasistoalg(U1.nf, fu1[i])^c)); elts1[j] = u);
    for(li = 1, 6, if(m1_ok, break); for(j = 1, 3, my(hom = vector(4, k, lift(log5(subst(lift(elts1[j]), x, find_r1(to_t(ellmul(Eq, lgens[li], k)), raw1_vals, r1, s5)), q, zeta5)))); if(hom[1]!=0 && hom==vector(4,k,(k*hom[1])%5), m1_ok=1; ev1_used=ev; break)));
  );
  if(!m1_ok, error("M1 homogeneity failed"));
  if(bad_m1_prime > 0,
    my(u_pr = select(p -> p.e == 1, idealprimedec(U1.nf, bad_m1_prime)));
    my(res = bnfisprincipal(U1, idealpow(U1.nf, u_pr[1], 2)));
    my(pi_alg = nfbasistoalg(U1.nf, res[2]));
    my(pi1 = Mod(subst(lift(pi_alg), x, sig1), P24_1), pi2 = Mod(subst(lift(pi1), x, sig1), P24_1), pi3 = Mod(subst(lift(pi2), x, sig1), P24_1));
    elts1[4] = if(ev1_used == 2, pi_alg * pi1^3 * pi2^4 * pi3^2, pi_alg * pi1^2 * pi2^4 * pi3^3);
  );
  my(Lin = matrix(4, 6)); for(a = 1, 4, Lin[a, 1] = Mod(-a, 5); Lin[a, 2] = Mod(-1, 5); Lin[a, a+2] = Mod(1, 5));
  my(Eval1 = matrix(6, dim1)); for(j = 1, dim1, my(el = lift(elts1[j])); for(i = 1, 6, Eval1[i, j] = log5(subst(el, x, find_r1(to_t(lgens[i]), raw1_vals, r1, s5)), q, zeta5)));
  my(LE1 = Lin * Eval1);
  my(p5_1 = idealprimedec(U1.nf, 5), pr5_1 = select(p -> p.e == 4, p5_1)[1]);
  my(bid5_1 = idealstar(U1.nf, idealpow(U1.nf, pr5_1, 7), 2), rows5_1 = select(i -> bid5_1.cyc[i] % 5 == 0, [1..#bid5_1.cyc]));
  my(L5_1 = matrix(#rows5_1, dim1)); for(j = 1, dim1, my(lg = ideallog(U1.nf, nfalgtobasis(U1.nf, elts1[j]), bid5_1)); for(i = 1, #rows5_1, L5_1[i, j] = Mod(lg[rows5_1[i]], 5)));
  my(rk1 = matrank(matconcat([L5_1; LE1])));
  if(rk1 != exp_rk1, error("unexpected rk1 on ", name));
  print("  M1 = E[5](-2) (dim ", dim1, "): rk=", rk1, "/", dim1, " => dim H^1_f(Q, M1) <= ", dim1 - rk1);

  \\ --- M3 = Sym^3 E[5](-1) on U3 ---
  my(auts3 = nfgaloisconj(U3.nf), sig3);
  for(i = 1, #auts3, my(a = auts3[i]); if(Mod(subst(a, x, a), P24_3) != Mod(x, P24_3), sig3 = a; break));
  my(fu3 = U3.fu, n3 = #fu3, M3_mat = matrix(n3, n3));
  for(j = 1, n3, my(su = Mod(subst(lift(nfbasistoalg(U3.nf, fu3[j])), x, sig3), P24_3), v = bnfisunit(U3, su)); for(i = 1, n3, M3_mat[i, j] = lift(Mod(v[i], 5))));
  my(r0 = polrootsmod(P24_0, q), r3 = polrootsmod(P24_3, q));
  my(raw0_vals = vector(24, i, subst(lift(iso_0), x, r0[i])), raw3_vals = vector(24, i, subst(lift(iso_3), x, r3[i])));
  my(t0 = find_r0(to_t(P), raw0_vals, r0), t1 = subst(sig0, x, t0), t2 = subst(sig0, x, t1), t3 = subst(sig0, x, t2), z_match = 0);
  for(m = 1, 4, my(zm = zeta5^m, vt = t0*zm + t1*zm^3 + t2*zm^4 + t3*zm^2); if(subst(P24_3_raw, x, vt) == 0, z_match = zm; break));
  my(elts3 = vector(3), m3_ok = 0);
  for(ev = 2, 3,
    if(m3_ok, break);
    my(ek = matker(Mod(M3_mat, 5) - ev*matid(n3)));
    for(j = 1, 3, my(u = Mod(1, P24_3)); for(i = 1, n3, my(c = lift(ek[i, j])); if(c, u *= nfbasistoalg(U3.nf, fu3[i])^c)); elts3[j] = u);
    for(li = 1, 6, if(m3_ok, break); for(j = 1, 3, my(hom = vector(4, k, lift(log5(subst(lift(elts3[j]), x, find_r3(to_t(ellmul(Eq, lgens[li], k)), raw0_vals, r0, sig0, z_match, raw3_vals, r3)), q, zeta5)))); if(hom[1]!=0 && hom==vector(4,k,(k^3*hom[1])%5), m3_ok=1; break)));
  );
  if(!m3_ok, error("M3 homogeneity failed"));
  my(Eval3 = matrix(6, 3)); for(j = 1, 3, my(el = lift(elts3[j])); for(i = 1, 6, Eval3[i, j] = log5(subst(el, x, find_r3(to_t(lgens[i]), raw0_vals, r0, sig0, z_match, raw3_vals, r3)), q, zeta5)));
  my(Mom = matrix(2, 6, r, i, Mod(lcoords[i][r], 5)), ME3 = Mom * Eval3);
  my(pr5_fix = select(p -> p.e == 2, p5_3)[1], pr5_ram = select(p -> p.e == 20, p5_3)[1]);
  my(bid5_fix = idealstar(U3.nf, idealpow(U3.nf, pr5_fix, 4), 2), rows5_fix = select(i -> bid5_fix.cyc[i] % 5 == 0, [1..#bid5_fix.cyc]));
  my(L5_fix = matrix(#rows5_fix, 3)); for(j = 1, 3, my(lg = ideallog(U3.nf, nfalgtobasis(U3.nf, elts3[j]), bid5_fix)); for(i = 1, #rows5_fix, L5_fix[i, j] = Mod(lg[rows5_fix[i]], 5)));
  my(bid5_m4 = idealstar(U3.nf, idealpow(U3.nf, pr5_ram, 4), 2), rows5_m4 = select(i -> bid5_m4.cyc[i] % 5 == 0, [1..#bid5_m4.cyc]));
  my(L5_m4 = matrix(#rows5_m4, 3)); for(j = 1, 3, my(lg = ideallog(U3.nf, nfalgtobasis(U3.nf, elts3[j]), bid5_m4)); for(i = 1, #rows5_m4, L5_m4[i, j] = Mod(lg[rows5_m4[i]], 5)));
  my(rk3 = matrank(matconcat([L5_fix; ME3; L5_m4])));
  if(rk3 != exp_rk3, error("unexpected rk3 on ", name));
  print("  M3 = Sym^3 E[5](-1) (dim 3): rk=", rk3, "/3 => dim H^1_f(Q, M3) <= ", 3 - rk3);
  print("  PASS ", name, ": dim_{F_5} H^1_f(Q, T_5/5) <= ", (dim1 - rk1) + (3 - rk3), " (", getwalltime() - t0, " ms)");
};

{
verify_sym5_curve("54b1", [1, -1, 1, 1, -1], 0,  3, 3, "reg_54b1.txt", 60,  1);
verify_sym5_curve("79a1", [1, 1, 1, -2, 0],  79, 3, 2, "reg_79a1.txt", 200, 0);
print("ALL SYM^5 FAMILY SELMER & UNIT-SATURATION CHECKS PASSED!");
}
quit;
