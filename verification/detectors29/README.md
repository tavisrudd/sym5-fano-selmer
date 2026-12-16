# Two graph evaluations modulo 29

From the paper directory with a C++17 compiler, Sage and PARI/GP run

```sh
(cd verification/detectors29 && sha256sum -c SHA256SUMS)
nix shell nixpkgs#sage nixpkgs#pari -c bash verification/detectors29/check.sh --full
```

The two primes are 71 and 971. For each of the four markings at each
prime, star.py sends the four nonidentity conjugacy representatives
to star.cpp for exhaustive enumeration of the descended lines and
addition of their marked points. It checks the trace counts, computes
the graph row both by linear algebra and by the polynomial identity
in pencil.gp, and transports the two conjugate values to the target
before taking their half-sum. The output check29.json records rows
(3,0) and (6,4), determinant 12 modulo 29. The inputs include the
parent directory modules listed in SHA256SUMS. BYTES gives file sizes.

The default run compares the certificate and pencil.txt byte for byte.
With --full, replay.py also checks all markings at 71 and both signs
of the second surface at 971 with the Sage routines, comparing against
replay.txt. This shares the geometric models. There is no second full
enumeration of the first surface at 971. These tests measure the
specializations. The comparison with global cohomology is in the paper.
