\\ Control K3: independent evaluation of |L_K(1,psi)|^2 for the order-six
\\ Hecke character psi of the octic line field of 176c2 at 7.
\\
\\ Independent code path: K is rebuilt from the j-invariant on X_0(7); psi is
\\ located in PARI's ray class group by matching induced Euler factors against
\\ the mod-7 Frobenius classes; Euler factors come from bnrisprincipal on prime
\\ ideals; the root number is PARI's bnrrootnumber; the smoothed contour formula
\\ is evaluated on Re w = 2 with weights c = 6, 8 (not 10, 11) by a plain
\\ trapezoid sum.  No prime stream, moment table or Euler-factor code of
\\ the certificate programs is used.  Non-rigorous: errors are estimated by cutoff, mesh and
\\ kernel variation.
\\
\\ Replay (from the repository root):
\\   nix shell nixpkgs#pari --command gp -q --default parisizemax=8G \
\\     --default nbthreads=20 k3_octic_hecke_value.gp </dev/null
\\ Environment K3_BMAX overrides the largest prime-norm cutoff (default 2e8;
\\ checkpoints 1e7, 2.5e7, 5e7, 1e8, 2e8 are reported when <= K3_BMAX).

default(realprecision, 38);
Bmax = if(getenv("K3_BMAX"), eval(getenv("K3_BMAX")), 2*10^8);
CHK = select(b -> b <= Bmax, [10^7, 25*10^6, 5*10^7, 10^8, 2*10^8]);
if(!#CHK || CHK[#CHK] != Bmax, CHK = concat(CHK, [Bmax]));
BLK = 125*10^4;        \\ rational-prime block width (checkpoints are multiples)
SIG = 2;               \\ integration line Re w = SIG
HH = 1/8;              \\ trapezoid mesh
JJ = 320;              \\ nodes j = -JJ..JJ, |t| <= 40
P0 = 0.8593315231725147;  \\ candidate value recorded in the certificate programs (R = P/P0)
HIDX = 22776299;          \\ unit-index bound recorded in the certificate programs

\\ ---------- the field: X_0(7) fibre over j(176c2) ----------
E = ellinit([0,-1,0,-77,289]);
if(ellglobalred(E)[1] != 176, error("conductor"));
f7 = (t^2+13*t+49)*(t^2+5*t+1)^3 - E.j*t;
f7 = f7*denominator(content(f7));
if(!polisirreducible(f7), error("X0(7) fibre reducible"));
gK = polredabs(f7);
K = bnfinit(gK, 1);
if(K.sign != [2,3] || abs(K.disc) != 2^4*7^7*11^6, error("octic invariants"));

\\ ---------- locate psi = a*det^2 in a ray class group ----------
bnr0 = bnrinit(K, [2^6*7^2, [1,1]], 1);
lg3(x) = znlog(Mod(x,7), Mod(3,7));    \\ iota: F_7^* -> mu_6, 3 -> zeta_6
lines = concat([[1,0]~], vector(7,i,[i-1,1]~));
lidx(v) = if(v[2]==0, 1, 2+lift(Mod(v[1],7)/v[2]));
\\ multiset of [orbit length f, exponent of psi(Frob^f)] for psi = a^s det^k
pred(M,s,k) =
{ my(seen=vector(8), out=List(), dt=lift(matdet(M)));
  for(i=1,8, if(seen[i], next);
    my(v=lines[i], w=v, f=0);
    until(lidx(w)==i, w=M*w; f++; seen[lidx(w)]=1);
    my(lam=lift(if(v[1]!=0, w[1]/v[1], w[2]/v[2])));
    listput(out, [f, (s*lg3(lam)+k*f*lg3(dt))%6]));
  vecsort(Vec(out));
}
frobdata = List();
{ forprime(p=3, 1500, if(p==7 || p==11, next);
    my(D=idealprimedec(K,p), a=ellap(E,p), n1=#select(P->P.f==1,D), M);
    M = if(Mod(a^2-4*p,7)==0 && n1==8, Mod(a/2,7)*matid(2), [0,-p;1,a]*Mod(1,7));
    listput(frobdata, [M, apply(P->P.f,D), apply(P->bnrisprincipal(bnr0,P,0),D)])); }
c0 = bnr0.cyc;
ex0(av,v) = (av[1]*v[1] + av[2]*v[2] + 3*sum(i=3,#c0, av[i]*v[i]))%6;
matches = List();
{ forvec(av=concat([[0,5],[0,5]], vector(#c0-2,i,[0,1])),
    my(ok=1);
    for(q=1,#frobdata, my([M,fs,L]=frobdata[q]);
      if(vecsort(vector(#L,i,[fs[i],ex0(av,L[i])])) != pred(M,1,2), ok=0; break));
    if(ok, listput(matches, av))); }
\\ Two characters match (a*det^2 and its principal-series partner d*det^2,
\\ which have isomorphic induced representations); pick the one ramified at
\\ the first real place.
chis = List();
{ foreach(matches, av,
    my(ch = vector(#c0, i, if(i<=2, (c0[i]/6)*av[i], (c0[i]/2)*av[i])));
    my(cd = bnrconductor(bnr0, ch));
    listput(chis, [ch, cd])); }
if(#chis != 2, error("expected two matching characters"));
sel = select(x -> x[2][2] == [1,0], Vec(chis));
if(#sel != 1, error("infinity type"));
cond = sel[1][2];
bf = bnrinit(K, cond, 1);
cf = bnrmap(bnrmap(bnr0, bf), sel[1][1]);
fcond = cond[1];
condnorm = idealnorm(K, fcond);
if(condnorm != 200704, error("conductor norm"));
if(bf.cyc != [6,6,2,2], error("ray group"));
cyc = bf.cyc;
psiexp(P) = { my(L=bnrisprincipal(bf,P,0)); (sum(i=1,#cyc, cf[i]*L[i]*(6/cyc[i])))%6; }
\\ the partner has the same Euler factors at every prime, ramified ones included
other = select(x -> x[2][2] != [1,0], Vec(chis))[1];
bfo = bnrinit(K, other[2], 1); cfo = bnrmap(bnrmap(bnr0, bfo), other[1]);
psiexpo(P) = { my(L=bnrisprincipal(bfo,P,0)); (sum(i=1,#bfo.cyc, cfo[i]*L[i]*(6/bfo.cyc[i])))%6; }
eulerf(p, bb, fc, pe) = { my(T='T); vecsort(apply(P->if(idealval(K,fc,P)>0, [P.f,-1], [P.f,pe(P)]), idealprimedec(K,p))); }
partner_ok = 1;
{ forprime(p=2, 3000, if(eulerf(p,bf,fcond,psiexp) != eulerf(p,bfo,other[2][1],psiexpo), partner_ok=0)); }
P11 = idealprimedec(K, 11);
val11 = vecsort(apply(P -> [P.e, psiexp(P)], P11));

\\ ---------- analytic data ----------
Lobj = lfuncreate([bf, cf]);
Acond = Lobj[5];
if(Acond != abs(K.disc)*condnorm, error("analytic conductor"));
lcost = lfuncost(Lobj, [1], 0)[1];
eps = bnrrootnumber(bf, cf);
z84 = exp(2*Pi*I/84);
rec7 = [0,-1,0,-4,0,-5,0,0,0,1,0,3,0,1,0,-4,0,3,0,3,0,2,0,-2];
epsrec = sum(k=1,#rec7, rec7[k]*z84^(k-1))/7;
Dc = sqrt(Acond)/(2*Pi)^4;

\\ ---------- Euler-product logs at the nodes w_j = SIG + i j HH ----------
z6 = exp(2*Pi*I/6);
fmaxp(p) = max(1, min(8, floor(log(Bmax)/log(p))));
blocksum(a, b) =
{ my(S=vector(2*JJ+1), cnt=0);
  forprime(p=a, b,
    my(D=idealprimedec(K, p, fmaxp(p)));
    foreach(D, P,
      my(n=p^P.f);
      if(n > Bmax || idealval(K, fcond, P) > 0, next);
      my(e=psiexp(P), ln=log(n*1.), kmax=max(1, floor(88/(SIG*ln))));
      cnt++;
      for(k=1, kmax,
        my(z=exp(-I*k*HH*ln), v=z6^((k*e)%6)*exp(-k*SIG*ln)/k*z^(-JJ));
        S += v*powers(z, 2*JJ))));
  [S, cnt];
}
export(K, bf, cf, cyc, fcond, Bmax, JJ, HH, SIG, z6, psiexp, fmaxp, blocksum, BLK);
nb = ceil(Bmax/BLK);
blocks = vector(nb);
{ parfor(i=1, nb, blocksum((i-1)*BLK+1, min(i*BLK, Bmax)), r, blocks[i]=r); }
nideals = sum(i=1,nb, blocks[i][2]);

\\ ---------- smoothed contour formula ----------
lgw(w,c) = 2*(lngamma(c)+lngamma(c+1)-lngamma(c+w)-lngamma(c+1-w));
Lone(S, c, step) =
{ my(tot=0);
  forstep(j=-JJ, JJ, step,
    my(w=SIG+I*j*HH, kw=exp((w-1)*log(Dc)+4*lngamma(w)+lgw(w,c)));
    my(Lp=exp(S[j+JJ+1]), Lm=conj(exp(S[-j+JJ+1])));
    tot += kw*(Lp/(w-1) + eps*Lm/w));
  tot*step*HH/(2*Pi);
}
fmt(x, d) = strprintf(Str("%.", d, "f"), x);
res = List();
{ foreach(CHK, B,
    my(S=vector(2*JJ+1), nid=0);
    for(i=1, nb, if(i*BLK <= B || (B==Bmax && i==nb), S += blocks[i][1]; nid += blocks[i][2]));
    foreach([6,8], c,
      foreach([1,2], step,
        my(L1=Lone(S,c,step), Pv=norm(L1));
        listput(res, strprintf("{\"cutoff\":%d,\"prime_ideals\":%d,\"kernel_c\":%d,\"mesh\":\"1/%d\",\"L1_re\":\"%s\",\"L1_im\":\"%s\",\"abs_L1_sq\":\"%s\",\"R_minus_1\":\"%s\"}",
          B, nid, c, 8/step, fmt(real(L1),15), fmt(imag(L1),15), fmt(Pv,15), strprintf("%.3e", Pv/P0-1)))))); }

{out = strprintf("{\"schema\":\"k3-octic-v1\",\"octic\":\"%s\",\"octic_sign\":[2,3],\"octic_abs_disc\":\"2^4*7^7*11^6\",\"ray_modulus_norm\":%d,\"ray_infinity\":%s,\"ray_cyc\":%s,\"chi\":%s,\"characters_matching_frobenius\":%d,\"partner_euler_factors_equal_p_le_3000\":%d,\"psi_exponents_above_11_by_e\":%s,\"analytic_conductor\":\"%d\",\"lfun_coefficients_required\":\"%d\",\"root_number_pari\":[\"%s\",\"%s\"],\"root_number_record_diff\":\"%.2e\",\"D\":\"%s\",\"line\":%d,\"node_halfwidth\":%d,\"P0_record\":\"%s\",\"isolation_relative_halfwidth\":\"%.3e\",\"results\":[%s]}",
  gK, condnorm, cond[2], cyc, cf, #matches, partner_ok, val11, Acond, lcost,
  fmt(real(eps),15), fmt(imag(eps),15), abs(eps-epsrec), fmt(Dc,6), SIG, JJ*HH, fmt(P0,16), 1./HIDX,
  strjoin(Vec(res), ","));}
print(out);
