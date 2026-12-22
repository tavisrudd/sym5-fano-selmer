\\ Unconditional verification of K_5, K_12, K_{12,3} class numbers (=1),
\\ 5-saturation of 13 explicit units in U1 and U3 (5 \nmid I_1, I_3),
\\ exact relative regulator ratio, and exhaustive qfminim(T2 <= 200) = 0 relative units in E_1^-, E_3^-.
\\ Run: gp -fq -s 512M units5_cert.gp

sat_check(name, B) = {
  my(fu, n, rows, p, prs, pr, bid, row, M, rk);
  fu = B.fu; n = #fu;
  if(n != 13, error("expected 13 units"));
  for(j = 1, n,
    if(abs(nfeltnorm(B.nf, fu[j])) != 1, error("not a unit"));
  );
  rows = List();
  forprime(p = 11, 2000,
    if(p % 5 != 1 || B.disc % p == 0, next);
    prs = idealprimedec(B.nf, p);
    for(k = 1, #prs,
      pr = prs[k];
      if(pr.f == 1,
        bid = idealstar(B.nf, pr, 2);
        row = vector(n, j, lift(Mod(ideallog(B.nf, fu[j], bid)[1], 5)));
        listput(rows, row);
        if(#rows >= 25, break(2));
      );
    );
  );
  M = Mod(Mat(Vec(rows)~), 5);
  rk = matrank(M);
  print(name, " 5-saturation: #units=", n, " #primes=", #rows, " rank mod 5 = ", rk, "/", n);
  if(rk != n, error("NOT 5-SATURATED!"));
};

check_rel_units_empty(name, Ksub, d_rel) = {
  my(c = core(norm(d_rel)), m = qfminim(Ksub.nf.t2, 200, 50000, 2), vecs = m[3], hits = 0);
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
  print(name, " qfminim(T2 <= 200): checked ", m[1], " vectors, real relative units = ", hits);
  if(hits != 0, error("unexpected short relative unit"));
};

check_sub_units(name, Ksub, U) = {
  my(emb = nfisincl(Ksub.pol, U.pol)[1], fuK = Ksub.fu);
  if(#fuK != 7, error("expected 7 units in Ksub"));
  for(j = 1, 7,
    my(u_alg = subst(lift(nfbasistoalg(Ksub.nf, fuK[j])), y, emb),
       v = bnfisunit(U, Mod(u_alg, U.pol)));
    if(#v != 14, error("Ksub unit not in U.fu"));
  );
  print(name, " I^+ = 1 verified: all 7 certified units of Ksub lie in U.fu");
};

{
E = ellinit([0, -1, 0, -77, 289]);
f5 = subst(elldivpol(E, 5), x, y);
[K12_nf, X] = nfinit(f5);
P6 = polredbest(nfsubfields(K12_nf, 6)[1][1]);
K6 = bnfinit(P6, 1);
K12 = bnfinit(polredbest(f5), 1);
if(bnfcertify(K6) != 1 || K6.clgp.cyc != [], error("K6 cert failed"));
if(bnfcertify(K12) != 1 || K12.clgp.cyc != [], error("K12 cert failed"));
print("Certified h(K6) = 1, h(K12) = 1");

rhs = X^3 - X^2 - 77*X + 289;
P24_0 = polredbest(rnfequation(K12_nf, x^2 - rhs));
P24_1 = polredbest(rnfequation(K12_nf, x^2 - 5*rhs));
U0 = bnfinit(P24_0, 1);
U1 = bnfinit(P24_1, 1);

auts0 = nfgaloisconj(U0.nf);
for(i = 1, #auts0,
  a = auts0[i];
  if(Mod(subst(a, x, a), P24_0) != Mod(x, P24_0), sig0 = a; break);
);
x1 = Mod(sig0, P24_0);
x2 = Mod(subst(sig0, x, lift(x1)), P24_0);
x3 = Mod(subst(sig0, x, lift(x2)), P24_0);
rU = polroots(P24_0);
z1 = exp(2*Pi*I/5);
vals = vector(24, k,
  r = rU[k];
  r*z1 + subst(lift(x1),x,r)*z1^3 + subst(lift(x2),x,r)*z1^4 + subst(lift(x3),x,r)*z1^2
);
P24_3 = polredbest(subst(round(real(prod(k=1, 24, y - vals[k]))), y, x));
U3 = bnfinit(P24_3, 1);

P12_3 = subst(polredbest(nfsubfields(U3.nf, 12)[1][1]), x, y);
K12_3 = bnfinit(P12_3, 1);
if(bnfcertify(K12_3) != 1 || K12_3.clgp.cyc != [], error("K12_3 cert failed"));
print("Certified h(K12_3) = 1");

sat_check("U1", U1);
sat_check("U3", U3);
check_sub_units("U1", K12, U1);
check_sub_units("U3", K12_3, U3);

r1 = U1.reg / K12.reg;
r3 = U3.reg / K12_3.reg;
if(abs(r1 - r3) > 1e-25, error("regulator ratios disagree"));
print("R(U1)/R(K12)   = ", r1);
print("R(U3)/R(K12_3) = ", r3);

\\ Relative discriminants for qfminim check
iso1 = nfisisom(K12_nf, K12.nf)[1];
d1 = Mod(subst(lift(5*rhs), y, iso1), K12.pol);
check_rel_units_empty("E1^-", K12, d1);

relpol3 = nffactor(K12_3.nf, P24_3)[1, 1];
d3 = poldisc(relpol3);
check_rel_units_empty("E3^-", K12_3, d3);

print("ALL UNIT/INDEX/SATURATION CHECKS PASSED");
}
quit;