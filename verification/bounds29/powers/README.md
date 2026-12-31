# Relative characters at 29 and direct odd powers of 176c2

31 December 2026. From this directory on 64-bit Linux, with Bash,
GNU coreutils, cmp, make, uv and Python 3.11 or later, run

```sh
make check
make direct
JOBS=4 make full
```

Each target includes the preceding checks. The commands use python-flint
0.9.0 and require Python assertions. The recorded checks used Python
3.14.3 and FLINT 3.6.0. With that Python package installed, one can also
use `bash replay.sh check`, `bash replay.sh direct` or
`bash replay.sh full`. SHA256SUMS includes the input manifest for
../../new69 and SIZES records byte counts. The runs are deterministic.

## Compact comparison

`make check` verifies the file hashes and the compact signed calculation
in ../../new69. It compares the entire vector of 13 upper endpoints
in millionths with relative_two_tests.json. It then repeats the isogeny
comparison with period bound 3.78, height ratio .3645/.763 and diagonal
ratio 4.73/9.57, rounding the gain down to the stated lower bounds.
For m = 0, 2, …, 12 it gives 51, 51, 52, 53, 56, 58, 61.

The four rounded prime sums in the final row of relative_character.jsonl
are additional trusted inputs to this check. The row must agree with
../../new69/relative_order34.json on the cutoff, number of primes,
trace digest and floor of the total sum. In each cosine term the check
uses the lower endpoint of the bucket for a positive weight and the
upper endpoint for a negative weight. Arb then gives the three order
bounds 13.791832, 11.931105 and 12.579168. Under the hypotheses in the
paper the orders coincide and are even. Thus m ≤ 10 and the last
entry 61 drops out. The arithmetic, comparison of realizations and
external analytic assumptions are outside this check.

## Recomputing prime sums

Both longer commands need the trace provider in ../../relative29.
Set ERGODIS_TOOLS to the absolute path of the Ergodis executable or
leave it unset with PARI/GP on PATH. The native executable used for
the traces has SHA-256
`fc8f30b25621f3a06e1ebc3eb2f8b5f8bfe64e864ea8d6481298c4eebde27b4c`.
Both providers must produce identical ordered bytes for
[0, −1, 0, −77, 289]. A separate sieve lists the expected primes.
The block width is 2²⁰ and the stream omits 2, 11 and 29. Use an
absolute TMPDIR with 1 GB free for direct and 20 GB for full. The
initial 64 blocks use eight workers. JOBS sets the number of workers
for the long calculation, between 1 and 12, default 1.

* `make direct` regenerates traces below 2²⁶. At 2 the Euler factor
  is 1. At 11 every power trace is 1. At 29 the good trace is zero.
  For n = 3, 5, 7, 9, 11 in that order, odd_direct.json gives the
  ceilings in millionths for prime powers below each indicated cutoff.
  For n = 11, odd_eleven.txt gives the larger cutoff, floor of the
  prime sum and ceiling of the order bound, both in millionths. The
  producers use Arb at 240 and 192 bits respectively. The two
  diagnostics use the same traces with conjugate eigenvalue sums
  and trigonometric sums in floating point.
* `make full` extends the stream to 12,288 blocks, covering 579,626,879
  primes strictly below 12 × 2³⁰. The digest at each cutoff hashes the
  concatenated binary SHA-256 digests of the individual blocks. For
  prime powers below the cutoff the four buckets group terms by the
  discrete logarithm of the eigenvalue ratio to base 2 modulo 29,
  reduced modulo 7 up to sign. The split test precedes the ratio
  calculation. A repeated root requiring a scalar test uses the line
  field polynomial from ../../relative29. The script adds local
  contributions at 11 and 29. The bucket sums, the three cosine sums
  and their total are rounded down in millionths. The upper bounds
  are rounded up. All rounding tests use 128-bit Arb intervals.
  The independent floating calculation enumerates projective fixed
  lines of companion powers to recover differences from the mean.
  It shares the trace stream and uses the combined sum for the mean.

The compact and direct commands passed. All relative milestones agree
with the recombination of the 12,288 stored block moments. The native
provider reproduced blocks 0, 1, 64 and 12,287 individually and PARI/GP
reproduced blocks 0 and 12,287, including the moment intervals. The
fixed-line diagnostic covers the full stream. The numerical evidence
trusts point counts and interval arithmetic. The diagnostic floating
sums do not certify rounding. Full regeneration here covers the new
prime sums. To regenerate the earlier signed inputs too, use the full
command in ../../new69/README.md.
