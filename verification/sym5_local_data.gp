\\ Analytic check: local data of E = 176c2 at 2 and 11, and the conductor
\\ exponents of Sym^n E at 2 predicted by the twist decomposition
\\   sigma_2(E) = chi_{-1} (x) sigma_2(E'),  E' = E twisted by Q(i), tame at 2,
\\ compared with PARI's lfunsympow (a separate computation of the same numbers).
\\ Replay: nix shell nixpkgs#pari --command gp -q sym5_local_data.gp < /dev/null
default(parisize, "200M");
E  = ellinit([0,-1,0,-77,289]);
Et = ellinit(elltwist(E, -4));          \\ twist by Q(sqrt(-1))
Etm = ellminimalmodel(Et);
{
printf("E: conductor %d, kodaira(2) %d, kodaira(11) %d, v2(Dmin) %d, v2(j) %d\n",
  ellglobalred(E)[1], elllocalred(E,2)[2], elllocalred(E,11)[2],
  valuation(ellminimalmodel(E).disc,2), valuation(E.j,2));
printf("E' = E (x) chi_-4: a-invariants %s, conductor %d, kodaira(2) %d, v2(Dmin) %d\n",
  Etm[1..5], ellglobalred(Et)[1], elllocalred(Et,2)[2], valuation(Etm.disc,2));
printf("local root numbers of E: w2 %d, w11 %d, global %d\n",
  ellrootno(E,2), ellrootno(E,11), ellrootno(E));
}
\\ Prediction at 2.  sigma' is tame; inertia acts by xi, xi^-1 with xi of order 3.
\\ n odd : Sym^n sigma = chi_-1 (x) (tame); no inertia invariants, every
\\         upper break equal to 1, so a = (n+1) + (n+1).
\\ n even: Sym^n sigma = Sym^n sigma' is tame: a = (n+1) - #{k : n-2k = 0 mod 3}.
pred2(n) = if(n%2, 2*(n+1), (n+1) - sum(k=0,n, (n-2*k)%3==0));
ok = 1;
{
for(n=1, 8,
  L = lfunsympow(E, n); N = L[5];
  a2 = valuation(N,2); a11 = valuation(N,11);
  printf("Sym^%d: conductor 2^%d * 11^%d (predicted 2^%d * 11^%d), sign %d\n",
    n, a2, a11, pred2(n), n, L[6]);
  if(a2 != pred2(n) || a11 != n || N != 2^a2*11^a11, ok = 0));
printf("predicted exponents agree for n = 1..8: %d\n", ok);
}
\\ Root numbers, n odd.  With sigma' = Ind theta (K/Q_2 unramified quadratic,
\\ theta of order 6), Sym^n sigma = A copies of sigma + B copies of
\\ (phi + phi^-1), phi = chi_-1 nu, nu unramified with nu(Frob)^2 = -1;
\\ A = #{0<=j<=(n-1)/2 : 3 does not divide n-2j}, B = the rest.
\\ w_2 = w_2(E)^A (-1)^B, w_11 = (-1)^n, w_inf = prod_{k odd <= n} i^(k+1).
{
ok = 1;
forstep(n=1, 9, 2,
  A = sum(j=0,(n-1)/2, (n-2*j)%3 != 0); B = (n+1)/2 - A;
  w2 = ellrootno(E,2)^A * (-1)^B; w11 = (-1)^n;
  winf = prod(j=0,(n-1)/2, I^(n-2*j+1));
  w = w2*w11*winf; L = lfunsympow(E, n);
  printf("Sym^%d: A=%d B=%d, predicted w2 %d w11 %d winf %d sign %d; lfunsympow sign %d\n",
    n, A, B, w2, w11, winf, w, L[6]);
  if(w != L[6], ok = 0));
printf("predicted signs agree for odd n = 1..9: %d\n", ok);
}
