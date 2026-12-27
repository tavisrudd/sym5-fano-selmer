# Upper bounds for the symmetric fifth power at 29

Run these commands from this directory on a 64-bit Linux system. Use
Rust and Cargo with the two lockfiles, FLINT with headers, pkg-config
and the bindgen CLI with libclang. The interval calculation was checked
with FLINT 3.5.0, bindgen 0.72.1 and 768-bit Arb precision. A Nix shell
with Rust already installed can run the compact check as follows.

```sh
nix-shell -p flint gmp mpfr pkg-config rust-bindgen --run 'make check'
```

The compact check verifies the file digests, exercises the prime sieve
and character calculation, and compares the interval verifier's output
with expected.txt. The interval calculation takes about five seconds
after compilation. Both Rust programs are deterministic. No random seed
is used. BYTES records input and output sizes. SHA256SUMS includes BYTES.

## What each computation checks

The inputs in traces/ are signed sums of upper bounds for Euler
coefficients. Their verification requires elliptic traces. The
[trace protocol](traces/README.md) gives the three ranges, the
providers and the conventions for agreeing on bytes. Use
`make regenerate` for the complete comparison or `make audit` for
a second sieve and character calculation. Both also run the compact
check. Changing providers gives a separate test of the point counts.
The archived tables are trusted inputs to the compact check.

The program in enclosures/ uses FLINT rational polynomials for exact
identities and Arb polynomials for outward rounding. Its Rust bindings
are generated from the installed headers. It uses strict inequalities on
whole enclosures. If intervals overlap a threshold, the check fails.

* euler.rs treats the two analytic estimates separately. It drops the
  singleton 121 from the whole-strip calculation and removes its exact
  excess from the short sum for the critical line. It checks separate
  endpoints for positive and negative sums, the determinant maxima,
  completion terms and tails. It uses no zero locations in the first
  calculation.
* packing.rs checks the finite residue costs by counting points directly
  for the good odd primes below 1433 other than 29. It checks the cosine
  minorant in real_weights.json on both meshes with the second derivative
  allowance. A row gives ten times the frequency and a million times the
  weight. The first four rows also enter the volume estimate.
* The same file expands the two zonal polynomials, verifies the Bessel
  quadratic forms over the rationals, encloses both transforms through
  degree 440 and checks the omitted derivatives. To test a polynomial
  on the unit interval it reverses the coefficients and translates by
  one. This produces the Bernstein coefficients in reverse order times
  positive binomial factors. The calculation uses bisection when the
  coefficients do not yet prove positivity.

The final inequalities are for 29 to the power b times the class number
ratio H. The multipliers 28.126 and 21.772 are both strictly less than
29. The local companion does not formalize this calculation. Its trust
base includes the Rust programs, compiler, native FLINT arithmetic and
the trace provider. The stronger bound also uses the Dedekind theorem
as an external result.
