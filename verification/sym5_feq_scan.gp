\\ Analytic check: numerical test of the functional equation of L(Sym^5 E, s),
\\ E = 176c2, built from scratch: Euler factors at good p from a_p (point
\\ counts), the hand-derived factors 1 at p = 2 and (1 - 11^-s)^-1 at p = 11,
\\ gamma factor Gamma_C(s) Gamma_C(s-1) Gamma_C(s-2), weight k = 6.  It does not
\\ use PARI's local conductor or root-number routines.  For every conductor
\\ 2^a 11^b ((a,b) = (10..13,5), (11,4), (12,4)) and sign +-1 it prints log2 of the
\\ functional-equation defect reported by lfuncheckfeq (about -(precision) when
\\ the equation holds, near 0 when it fails).  It then compares the first
\\ Dirichlet coefficients with those of lfunsympow(E,5).
\\ Replay: nix shell nixpkgs#pari --command gp -q sym5_feq_scan.gp < /dev/null
default(parisize, "2G"); default(parisizemax, "6G");
default(realprecision, 19);
E = ellinit([0,-1,0,-77,289]);
\\ Local factor P_p(X) = prod_{k=0}^{5} (1 - alpha^(5-k) beta^k X) at good p.
sympow5(p) = {
  \\ power sums S[n] = alpha^n + beta^n, alpha + beta = a_p, alpha beta = p
  my(t = ellap(E,p), S = vector(5)); S[1] = t; S[2] = t^2 - 2*p;
  for(n=3, 5, S[n] = t*S[n-1] - p*S[n-2]);
  (1 - S[5]*'X + p^5*'X^2) * (1 - p*S[3]*'X + p^5*'X^2) * (1 - p^2*S[1]*'X + p^5*'X^2);
}
localfac(p) = if(p==2, 1, p==11, 1 - 'X, sympow5(p));
M = 4600000;   \\ lfuncheckfeq needs 4580630 coefficients at 2^13 11^5
an = direuler(p=2, M, 1/localfac(p));
Vga = [-2,-1,-1,0,0,1];
{
best = [];
foreach([[10,5],[11,5],[12,5],[13,5],[12,4],[11,4]], ab, a = ab[1]; b = ab[2]; foreach([1,-1], eps,
  N = 2^a*11^b;
  L = lfuncreate([(n)->if(n > M, error("need ", n, " coefficients"), an[1..n]), 0, Vga, 6, N, eps]);
  d = iferr(lfuncheckfeq(L), err, printf("  error: %s\n", errname(err)); 0);
  printf("2^%d 11^%d sign %2d : feq defect 2^%d\n", a, b, eps, d);
  best = concat(best, [[d, a, b, eps]])));
best = vecsort(best, 1);
printf("best: 2^%d 11^%d sign %d (defect 2^%d); runner-up defect 2^%d\n",
  best[1][2], best[1][3], best[1][4], best[1][1], best[2][1]);
Ls = lfunsympow(E, 5);
printf("first %d coefficients equal those of lfunsympow(E,5): %d\n",
  20000, lfunan(Ls, 20000) == an[1..20000]);
}
