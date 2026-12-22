\\ Reproducible PARI/GP verification of the p=5 ordinary Kummer upper bound
\\ dim_{F_5} H^1_f(Q, T/5) <= 2 for E = 176c2 (assuming 5 \nmid h(U1), h(U3),
\\ which is certified unconditionally by units5_cert.gp + hecke5_cert.py).
\\ Run: gp -fq -s 512M screen5.gp

find_r0(R, raw0_vals, r0, k_shift) = {
  my(v = R[2] + k_shift*R[1]);
  for(i=1, 24, if(raw0_vals[i] == v, return(r0[i])));
  error("r0 not found");
};
find_r1(R, raw1_vals, r1, s5, k_shift) = {
  my(v = s5*R[2] + k_shift*R[1]);
  for(i=1, 24, if(raw1_vals[i] == v, return(r1[i])));
  error("r1 not found");
};
find_r3(R, raw0_vals, r0, k_shift, sig0, z_match, raw3_vals, r3) = {
  my(a0 = find_r0(R, raw0_vals, r0, k_shift), a1 = subst(sig0, x, a0), a2 = subst(sig0, x, a1), a3 = subst(sig0, x, a2), v3);
  v3 = a0*z_match + a1*z_match^3 + a2*z_match^4 + a3*z_match^2;
  for(i=1, 24, if(raw3_vals[i] == v3, return(r3[i])));
  error("r3 not found");
};
log5(val, q, zeta5) = {
  my(w = val^((q-1)/5));
  for(k=0, 4, if(zeta5^k == w, return(Mod(k, 5))));
  error("not 5th root");
};

{
E = ellinit([0, -1, 0, -77, 289]);
print("E = 176c2: a_3=", ellap(E, 3), " a_5=", ellap(E, 5), " a_7=", ellap(E, 7), " a_11=", ellap(E, 11), " a_13=", ellap(E, 13));
if(ellap(E, 5) != -3 || ellap(E, 11) != 1, error("unexpected traces"));

\\ 1. Exact local Tamagawa numbers at q=11 for T_quot = Sym^5 T_5(E)(-2) and T_sym = Gamma^5 T_5(E)(-2)
M_quot = matrix(6, 6, i, j, if(j >= i, binomial(j-1, i-1) * 3^(j-i), 0)) - matid(6);
D = matdiagonal([1, 5, 10, 10, 5, 1]);
M_sym = D^-1 * M_quot * D;
F_diag = matdiagonal(vector(6, k, 11^(6-k) - 11^2));
snf_q = matsnf(matconcat([M_quot; F_diag]));
snf_s = matsnf(matconcat([M_sym; F_diag]));
v5_q = sum(i=1, #snf_q, if(snf_q[i], valuation(snf_q[i], 5), 0));
v5_s = sum(i=1, #snf_s, if(snf_s[i], valuation(snf_s[i], 5), 0));
if(v5_q != 2 || v5_s != 2, error("unexpected local Tamagawa order at 11"));
print("Local q=11 verified: v_5(#H^0(Q_11, V/T_quot)) = v_5(#H^0(Q_11, V/T_sym)) = 2 => c_{11,5} = 5");

\\ 2. Certify K6, K12 and build U0, U1, U3
f5 = subst(elldivpol(E, 5), x, y);
if(!polisirreducible(f5), error("f5 reducible"));
[K12_nf, X] = nfinit(f5);
P6 = polredbest(nfsubfields(K12_nf, 6)[1][1]);
K6 = bnfinit(P6, 1);
K12 = bnfinit(polredbest(f5), 1);
if(bnfcertify(K6) != 1 || K6.clgp.cyc != [], error("K6 cert failed"));
if(bnfcertify(K12) != 1 || K12.clgp.cyc != [], error("K12 cert failed"));
print("K6  certified: disc=", factor(K6.disc), " cl=[]");
print("K12 certified: disc=", factor(K12.disc), " cl=[]");

rhs = X^3 - X^2 - 77*X + 289;
[P24_0_raw, a0_poly, k0_shift] = rnfequation(K12_nf, x^2 - rhs, 1);
[P24_1_raw, a1_poly, k1_shift] = rnfequation(K12_nf, x^2 - 5*rhs, 1);
[P24_0, iso_0] = polredbest(P24_0_raw, 1);
[P24_1, iso_1] = polredbest(P24_1_raw, 1);
U0 = bnfinit(P24_0, 1);
U1 = bnfinit(P24_1, 1);

auts0 = nfgaloisconj(U0.nf);
for(i=1, #auts0, a = auts0[i]; if(Mod(subst(a, x, a), P24_0) != Mod(x, P24_0), sig0 = a; break));
x1 = Mod(sig0, P24_0);
x2 = Mod(subst(sig0, x, lift(x1)), P24_0);
x3 = Mod(subst(sig0, x, lift(x2)), P24_0);
rU = polroots(P24_0);
z1 = exp(2*Pi*I/5);
vals = vector(24, k, r = rU[k]; r*z1 + subst(lift(x1),x,r)*z1^3 + subst(lift(x2),x,r)*z1^4 + subst(lift(x3),x,r)*z1^2);
P24_3_raw = subst(round(real(prod(k=1, 24, y - vals[k]))), y, x);
[P24_3, iso_3] = polredbest(P24_3_raw, 1);
U3 = bnfinit(P24_3, 1);
if(#nfisisom(U1.nf, U3.nf) != 0, error("U1 and U3 should not be isomorphic"));
if(U1.clgp.cyc != [2] || U3.clgp.cyc != [2], error("unexpected class groups"));
if(factor(U1.disc) != [2, 32; 5, 25; 11, 16] || factor(U3.disc) != [2, 32; 5, 25; 11, 16], error("unexpected disc"));
print("U1, U3 built: sig=", U1.sign, " disc=", factor(U1.disc), " cl=", U1.clgp.cyc);

\\ 3. Split prime q = 8861 for E[5] (used for linearity on U1 and moments on U3)
q = 8861;
Eq = ellinit([0, -1, 0, -77, 289] * Mod(1, q));
rx = polrootsmod(elldivpol(E, 5), q);
pts = List();
for(i=1, #rx, xx = rx[i]; yy = sqrt(xx^3 - xx^2 - 77*xx + 289); listput(pts, [xx, yy]); listput(pts, [xx, -yy]));
pts = Vec(pts);
P = pts[1];
for(i=2, #pts, if(ellweilpairing(Eq, P, pts[i], 5) != Mod(1, q), Q = pts[i]; break));
zeta5 = ellweilpairing(Eq, P, Q, 5);
s5 = sqrt(Mod(5, q));
lgens = concat([P], vector(5, a, elladd(Eq, ellmul(Eq, P, a-1), Q)));
lcoords = [[1, 0], [0, 1], [1, 1], [2, 1], [3, 1], [4, 1]];

\\ 4. Bound dim H^1_f(Q, M1) <= 1 via U1[eig2] units + L5_fixed + linearity at q=8861 (NO L11_unr!)
auts1 = nfgaloisconj(U1.nf);
for(i=1, #auts1, a = auts1[i]; if(Mod(subst(a, x, a), P24_1) != Mod(x, P24_1), sig1 = a; break));
fu1 = U1.fu; n1 = #fu1;
M1_mat = matrix(n1, n1);
for(j=1, n1,
  su = Mod(subst(lift(nfbasistoalg(U1.nf, fu1[j])), x, sig1), P24_1);
  v = bnfisunit(U1, su);
  for(i=1, n1, M1_mat[i, j] = lift(Mod(v[i], 5)));
);
e1_2 = matker(Mod(M1_mat, 5) - 2*matid(n1));
if(#e1_2 != 3, error("unexpected U1 eig2 dim"));
elts1 = vector(3);
for(j=1, 3,
  prod_u = Mod(1, P24_1);
  for(i=1, n1, c = lift(e1_2[i, j]); if(c, prod_u *= nfbasistoalg(U1.nf, fu1[i])^c));
  elts1[j] = prod_u;
);
r1 = polrootsmod(P24_1, q);
raw1_vals = vector(24, i, subst(lift(iso_1), x, r1[i]));
hom1 = vector(4, k, lift(log5(subst(lift(elts1[1]), x, find_r1(ellmul(Eq, P, k), raw1_vals, r1, s5, k1_shift)), q, zeta5)));
if(hom1 != vector(4, k, (k * hom1[1]) % 5) || hom1[1] == 0, error("U1 eig2 not degree-1 homogeneous"));
Lin = matrix(4, 6);
for(a=1, 4, Lin[a, 1] = Mod(-a, 5); Lin[a, 2] = Mod(-1, 5); Lin[a, a+2] = Mod(1, 5));
Eval1 = matrix(6, 3);
for(j=1, 3, el_l = lift(elts1[j]); for(i=1, 6, Eval1[i, j] = log5(subst(el_l, x, find_r1(lgens[i], raw1_vals, r1, s5, k1_shift)), q, zeta5)));
LE1 = Lin * Eval1;
p5_1 = idealprimedec(U1.nf, 5);
for(k=1, #p5_1, if(p5_1[k].e == 4, pr5_1 = p5_1[k]));
bid5_1 = idealstar(U1.nf, idealpow(U1.nf, pr5_1, pr5_1.e + floor(pr5_1.e/4) + 2), 2);
rows5_1 = select(i -> bid5_1.cyc[i] % 5 == 0, [1..#bid5_1.cyc]);
L5_1 = matrix(#rows5_1, 3);
for(j=1, 3, lg = ideallog(U1.nf, nfalgtobasis(U1.nf, elts1[j]), bid5_1); for(i=1, #rows5_1, L5_1[i, j] = Mod(lg[rows5_1[i]], 5)));
rk1 = matrank(matconcat([L5_1; LE1]));
if(rk1 != 2, error("U1 rank check failed"));
print("M1 = E[5](-2) in U1[eig2] (units): rk(L5_fixed)=", matrank(L5_1), " rk(Lin)=", matrank(LE1), " rk(L5+Lin)=", rk1, "/3 => dim H^1_f(Q, M1) <= 1");

\\ 5. Bound dim H^1_f(Q, M2) <= 1 via U3[eig3] 11-units (dim 4) + L5_fixed + Moments(q=8861) + L5_psi2(m=4 at p5[1])
auts3 = nfgaloisconj(U3.nf);
for(i=1, #auts3, a = auts3[i]; if(Mod(subst(a, x, a), P24_3) != Mod(x, P24_3), sig3 = a; break));
fu3 = U3.fu; n3 = #fu3;
M3_mat = matrix(n3, n3);
for(j=1, n3,
  su = Mod(subst(lift(nfbasistoalg(U3.nf, fu3[j])), x, sig3), P24_3);
  v = bnfisunit(U3, su);
  for(i=1, n3, M3_mat[i, j] = lift(Mod(v[i], 5)));
);
e3_3 = matker(Mod(M3_mat, 5) - 3*matid(n3));
if(#e3_3 != 3, error("unexpected U3 eig3 dim"));
p11_3 = idealprimedec(U3.nf, 11);
u11_primes = select(p -> p.e == 1, p11_3);
res11 = bnfisprincipal(U3, idealpow(U3.nf, u11_primes[1], 2));
if(res11[1] != vector(#U3.clgp.cyc)~, error("u11_primes[1]^2 not principal"));
pi_alg = nfbasistoalg(U3.nf, res11[2]);
pi1 = Mod(subst(lift(pi_alg), x, sig3), P24_3);
pi2 = Mod(subst(lift(pi1), x, sig3), P24_3);
pi3 = Mod(subst(lift(pi2), x, sig3), P24_3);
alpha11 = pi_alg * pi1^2 * pi2^4 * pi3^3;
elts3 = vector(4);
for(j=1, 3,
  prod_u = Mod(1, P24_3);
  for(i=1, n3, c = lift(e3_3[i, j]); if(c, prod_u *= nfbasistoalg(U3.nf, fu3[i])^c));
  elts3[j] = prod_u;
);
elts3[4] = alpha11;

r0 = polrootsmod(P24_0, q);
r3 = polrootsmod(P24_3, q);
raw0_vals = vector(24, i, subst(lift(iso_0), x, r0[i]));
raw3_vals = vector(24, i, subst(lift(iso_3), x, r3[i]));
t0 = find_r0(P, raw0_vals, r0, k0_shift);
t1 = subst(sig0, x, t0); t2 = subst(sig0, x, t1); t3 = subst(sig0, x, t2);
for(m=1, 4, zm = zeta5^m; vt = t0*zm + t1*zm^3 + t2*zm^4 + t3*zm^2; if(subst(P24_3_raw, x, vt) == 0, z_match = zm; break));
hom3 = vector(4, k, lift(log5(subst(lift(elts3[1]), x, find_r3(ellmul(Eq, P, k), raw0_vals, r0, k0_shift, sig0, z_match, raw3_vals, r3)), q, zeta5)));
if(hom3 != vector(4, k, (k^3 * hom3[1]) % 5) || hom3[1] == 0, error("U3 eig3 not degree-3 homogeneous"));

Eval3 = matrix(6, 4);
for(j=1, 4, el_l = lift(elts3[j]); for(i=1, 6, Eval3[i, j] = log5(subst(el_l, x, find_r3(lgens[i], raw0_vals, r0, k0_shift, sig0, z_match, raw3_vals, r3)), q, zeta5)));
Mom = matrix(2, 6, r, i, Mod(lcoords[i][r], 5));
ME3 = Mom * Eval3;

p5_3 = idealprimedec(U3.nf, 5);
for(k=1, #p5_3, if(p5_3[k].e == 2, pr5_fix = p5_3[k]); if(p5_3[k].e == 20, pr5_ram = p5_3[k]));
bid5_fix = idealstar(U3.nf, idealpow(U3.nf, pr5_fix, pr5_fix.e + floor(pr5_fix.e/4) + 2), 2);
rows5_fix = select(i -> bid5_fix.cyc[i] % 5 == 0, [1..#bid5_fix.cyc]);
L5_fix = matrix(#rows5_fix, 4);
for(j=1, 4, lg = ideallog(U3.nf, nfalgtobasis(U3.nf, elts3[j]), bid5_fix); for(i=1, #rows5_fix, L5_fix[i, j] = Mod(lg[rows5_fix[i]], 5)));

\\ Non-ordinary quotient psi_2 = unr(2) at p5_ram (e=20, t_K=1): upper jump 1.3 > 0.5 detected at m=4 (k=3)
bid5_m4 = idealstar(U3.nf, idealpow(U3.nf, pr5_ram, 4), 2);
rows5_m4 = select(i -> bid5_m4.cyc[i] % 5 == 0, [1..#bid5_m4.cyc]);
L5_m4 = matrix(#rows5_m4, 4);
for(j=1, 4, lg = ideallog(U3.nf, nfalgtobasis(U3.nf, elts3[j]), bid5_m4); for(i=1, #rows5_m4, L5_m4[i, j] = Mod(lg[rows5_m4[i]], 5)));

Comb3 = matconcat([L5_fix; ME3; L5_m4]);
rk3 = matrank(Comb3);
if(rk3 != 3, error("U3 11-unit rank check failed"));
K3 = matker(Comb3);
print("M2 = Sym^3 E[5](-1) in U3[eig3] (11-units): rk(L5_fix+Mom+L5_m4)=", rk3, "/4 => dim H^1_f(Q, M2) <= 1");

\\ 6. Verify unique survivor w_diff in H^1_f(Q, M2) has nonzero 5th-power residue symbol
\\    at primes above q = 353, 599, 617 with 5 | (q^f - 1) (non-fixed lines of degree f = 4, 2, 4),
\\    so 5*Lambda_q(A) = 5*Lambda_q(B) = 0 mod 5 forces cl_5(A), cl_5(B) into H^1_f(Q, T_sym)
w_diff = Mod(1, P24_3);
for(j=1, 4, c = lift(K3[j, 1]); if(c, w_diff *= elts3[j]^c));
for(qi=1, 3,
  qq = [353, 599, 617][qi];
  pqq = idealprimedec(U3.nf, qq);
  prs = select(p -> (qq^p.f - 1) % 5 == 0, pqq);
  if(#prs == 0, error("no 5th-power primes above q=", qq));
  nz = 0;
  for(k=1, #prs,
    bidq = idealstar(U3.nf, prs[k], 2);
    if(bidq.cyc[1] % 5 != 0, error("5 does not divide residue group order"));
    if(ideallog(U3.nf, nfalgtobasis(U3.nf, w_diff), bidq)[1] % 5 != 0, nz++);
  );
  if(nz == 0, error("w_diff vanished at all 5th-power primes above q=", qq));
);
print("Unique M2 survivor w_diff has nonzero 5th-power residue symbol at q = 353, 599, 617 => cl_5(A), cl_5(B) in H^1_f(Q, T_sym)");

\\ 7. Conductor norm of U1/K6
relpol = nffactor(K6.nf, U1.pol)[1, 1];
cond = rnfconductor(K6, relpol);
cnorm = idealnorm(K6.nf, cond[1][1]);
if(cnorm != 6400, error("unexpected conductor norm"));
print("Hecke character conductor norm over K6 = ", cnorm, " arch = ", cond[1][2]);
print("ALL CHECKS PASSED: dim_{F_5} H^1_f(Q, T_sym/5) <= 1 + 1 = 2 and dim_{F_5} H^1_f(Q, T_quot/5) <= 2");
}
quit;
