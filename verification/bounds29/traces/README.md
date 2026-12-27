# Signed Euler coefficients at 29

The three files give upper coefficients for two faithful products for
the curve 176c2, with Weierstrass coefficients `[0,-1,0,-77,289]`.
Only the first file includes prime powers. The logarithmic weights,
analytic tails and the local adjustment at 121 belong to the enclosing
calculation.

## Replay

Run these commands in `verification/bounds29/traces`. Rust 1.100.0
and Cargo 1.100.0 were used with the locked dependencies. The first
two commands check the files, character table and sieve without a
point count provider.

```sh
sha256sum -c SHA256SUMS
cargo test --release --locked
```

The default provider is the native Ergodis executable. Set
`ERGODIS_TOOLS` to its path if it is absent from the search path.
The binary used for the tables has SHA-256
`fc8f30b25621f3a06e1ebc3eb2f8b5f8bfe64e864ea8d6481298c4eebde27b4c`.
The public alternative uses PARI/GP 2.17.3 with `pointcounts.gp`.
To use that route, run `export TRACE_PARI_GP=gp` before the following
commands. It takes precedence over Ergodis.

```sh
export RAYON_NUM_THREADS=10
cargo test --release --locked -- --ignored
cargo run --release --locked -- check all
```

The provider test checks four small primes and the first complete
window of each extension table, using both coefficient calculations.
The last command regenerates every window and compares the three
files byte for byte without overwriting them. Substitute `bins`,
`direct_all.json` or `direct_one.json` for `all` to check one range.
To write fresh files, use `generate` in place of `check` in a separate
copy. The full replay requires nearly 249 million elliptic curve
traces. Each worker uses one provider process and one temporary list
of primes at a time. Reduce the thread count to limit memory use.

Run `cargo run --release --locked -- audit all` for the alternative
calculation. It sieves odd integers in the first two ranges and
integers congruent to 1 modulo 29 in the third. It evaluates the
primitive character sum by reduction modulo the cyclotomic polynomial
Φ₂₈ and, in the two extension ranges, uses the equivalent scalar
test with 4⁻¹ = 631 modulo 841 and a separate signed accumulator.
Both modes use the same prime seeds and point count provider unless
the provider is changed. Only changing providers checks the elliptic
traces independently.

The native replay matches all three files. Independent point counting
with PARI/GP covers the complete first range, including its trace
digest, and the first signed row of each extension. Run those checks
with

```sh
TRACE_PARI_GP=gp cargo run --release --locked -- audit bins
TRACE_PARI_GP=gp cargo test --release --locked -- --ignored
```

## Trace protocol

For each window, the input file has one decimal prime per line
in increasing order. The native call is

```sh
ergodis-tools symmetric-power-l ap --curve 0,-1,0,-77,289 --primes FILE --verify
```

A compatible executable must write exactly one line per input prime,
in order, with decimal `p`, one space, decimal signed `a_p` (no leading
plus) and LF. Here `a_p = p + 1 − #E(𝔽_p)`. The Rust program checks
the exit status, order, length and Hasse bound. The raw stream of each
window is hashed with SHA-256. A second SHA-256 over the concatenated
32-byte hashes in increasing window order gives the range digest.
These comparisons detect changed traces. Point counting itself is
trusted to the selected provider.

## Ranges and file formats

| File | Half-open range | Included terms | Window width | Windows |
| --- | --- | --- | --- | --- |
| `bins` | [0, 2²⁶) | prime powers | 2²⁰ | 64 |
| `direct_all.json` | [2²⁶, 2³²) | all 199,322,412 primes | 2²¹ | 2,016 |
| `direct_one.json` | [2³², 2³⁵) | 45,604,485 primes congruent to 1 modulo 29 | 2²⁶ | 448 |

The segmented sieve strikes multiples of every prime up to the square
root of the last integer in the window, starting at its square or
later. In the final range it visits only 1 modulo 58, which includes
every eligible odd prime. Primes 2, 11 and 29 are excluded from the
trace calls. At 2 and 29 the local traces vanish.

At a good prime set t₀ = 2, t₁ = a_p and tⱼ = a_p tⱼ₋₁ − p tⱼ₋₂.
For m = pʲ and each distinct root x of X² − tⱼ X + m modulo 29,
sum the twelve faithful characters at m³/x⁵. The two products give
the same sum by exchanging roots. A positive sum is multiplied by
30 if tⱼ² − 4m vanishes modulo 841. Scalar reduction would force
this congruence and would yield 30 lines. A negative sum retains
multiplicity one to give an upper bound.

Each row of `bins` is `left width j signed_sum`. The dyadic width is
`2^max(0, floor(log2(m)) − 8)`.
Rows use a half-open interval starting at a multiple of the width.
Signs are summed separately with negative rows first at a fixed
interval and exponent. Powers of 11 have singleton rows with value 2
for j = 1 and upper bound 24 for j = 2 through 7. **Before weighting,
replace the coefficient of the unique row `121 1 2 24` by zero.**
At this power the two local character sums are −2 and +2. The range
digest for the good primes in the first file is
`9117d378f75847881cba81531a9fffc489dd632b38eabee7297fc461b0fa893e`.

Each extension file contains `digest` and `rows`. Every row is
`[prime_count, positive_sum, negative_sum]` in increasing window order.
The files contain no terms for omitted powers or the infinite tail.
