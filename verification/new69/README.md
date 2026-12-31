# Two signed tests at 29

30 December 2026. From this directory, with Bash, GNU coreutils, cmp,
Python 3.11 or later and assertions enabled, run

```sh
uv run --no-project --with python-flint==0.9.0 bash replay.sh check
uv run --no-project --with python-flint==0.9.0 bash replay.sh full
```

The compact check verifies the manifest and the minorant in minor33.txt
on a half period by interval subdivision (751 leaves). It verifies all
three Gaussian polynomials by exact Bernstein subdivision in every
real dimension 2d with d = 18, 21, …, 36, including the degree 94
witness at d = 33. It uses the elementary volume estimate for
d = 3, 6, …, 15. The check evaluates the cost of shifting by four
and the bounds for d = 3m, 0 ≤ m ≤ 12. The last triangular floor
gives d < 39, hence d ≤ 36. The largest upper endpoint is
69.944132, stored in millionths. The conclusions depend on the analytic
and arithmetic hypotheses and inequalities in the paper.

The compact check trusts the signed prime upper endpoint in
relative_smooth.json, the 33 triangular floors in relative_triangles.json
and the last floor in relative_order34.json. Each integer endpoint
is in millionths. Full regeneration requires PARI/GP on PATH or
ERGODIS_TOOLS set to the absolute executable path as in ../relative29.
Use JOBS to set the number of parallel long windows (default one).
The short run uses eight threads. Set TMPDIR to a volume with several
GB free. Full regeneration includes the expensive prime enumeration.

The short stream below 2^26 uses the field and trace routines in
../relative29. Its coefficient digest must agree with the previous
replay. The signed sum uses 4096 interpolation intervals and 60 series
terms. The long run covers 12288 consecutive blocks of length 2^20,
ending strictly below 12884901888. Every good trace passes the Hasse
check and the two local coefficient expansions must agree. The long
replay checks the milestone digests and reconstructs all triangle
floors, switching from direct short sums to block moments at 2^20.
The saved block moments reproduced all milestones and the direct
short stream reproduced the signed endpoints and small triangles.
This checks extraction independently of the original aggregation.
The trace routine and field data remain trusted. The witness vectors
are inputs. No optimization or random search enters the replay.

SHA256SUMS covers the inputs, programs and outputs. SIZES gives byte
counts in the same working directory.
