\\ Verify anticyclotomic order-29 transfer arithmetic inputs for E = 176c2:
\\ 1. Inert-prime obstruction: -3, 3, 21 are all quadratic nonresidues mod 29.
\\ 2. M = Q(sqrt(-11)) has 29 inert (so anticyclotomic chi is locally trivial at 29).
\\ 3. Smallest split primes q = 1 mod 29 in M with Frob_q of order 5 or 3 mod 29: q = 1567, 1741, 15139.
\\ Run: gp -fq check_pair.gp

{
\\ 1. Inert-prime obstruction at p = 29
if(kronecker(-3, 29) != -1 || kronecker(3, 29) != -1 || kronecker(21, 29) != -1,
  error("expected -3, 3, 21 non-squares mod 29"));
print("1. Inert-prime obstruction verified: kronecker({-3, 3, 21}, 29) = (-1, -1, -1)");

\\ 2. M = Q(sqrt(-11))
if(kronecker(-11, 29) != -1, error("expected 29 inert in Q(sqrt(-11))"));
print("2. M = Q(sqrt(-11)): 29 is inert (kronecker(-11, 29) = -1)");

\\ 3. Smallest split primes q = 1 mod 29 in M with order 5 or 3 mod 29
E = ellinit([0, -1, 0, -77, 289]);
found = List();
forstep(q = 59, 20000, 58,
  if(!isprime(q) || kronecker(-11, q) != 1, next);
  a = ellap(E, q) % 29;
  if(a == 5 || a == 23 || a == 28,
    ord = if(a == 28, 3, 5);
    listput(found, [q, ellap(E, q), a, ord, (q - 1) / 29]);
    if(#found >= 3, break);
  );
);
expected = [1567, 1741, 15139];
for(i = 1, 3,
  r = found[i];
  if(r[1] != expected[i], error("unexpected prime"));
  print("3.", i, " q=", r[1], " a_q=", r[2], " (mod 29=", r[3], ") ord=", r[4], " (q-1)/29=", r[5]);
);
print("ALL ANTICYCLOTOMIC ARITHMETIC CHECKS PASSED");
}
quit;
