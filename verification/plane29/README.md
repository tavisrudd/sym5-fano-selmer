# The two local period rows at 29

The two fixed columns $e_4$ and $e_5+e_3$ distinguish the marked
classes for every nonzero admissible vector of coefficients. The
following calculations verify the finite arithmetic in the proof of
local independence. The geometric bound on the degree of the scalar,
the constraints on its coefficients, the divided period formula,
the change of basis and the nonvanishing of the actual scalar are
mathematical inputs from the paper.

## Replay

From the paper root run

```sh
python3 verification/plane29/check.py
```

Use Python 3.10 or later with the standard library (tested with
CPython 3.13.18 on Linux). The computation uses a single process at
a time and small arrays of integers. It requires no network, random
choices, external data or temporary files. The driver checks
`SHA256SUMS`, runs each program in isolation, compares its output
byte for byte with its JSON certificate and compares the shared
entries across the two methods. To reproduce the individual JSON
files on standard output, run `python3 horizontal.py` and
`python3 rational.py` in this directory with assertions enabled.

| $c$ | determinant of the three coefficient columns | fixed minor in order $u^2,uv,v^2$ | discriminant |
| --- | --- | --- | --- |
| 5 | 28 | 26, 11, 9 | 26 |
| −5 | 2 | 19, 6, 22 | 17 |

## Inputs and conventions

Work over the field of 29 elements with the short root equation
of the paper. Write $A$ for its linear coefficient, $B$ for its
constant coefficient and $R=-12z(z+27)(z-5)$. Put $g=1/R$ and
$a=-(1/z+2/(z+27)+6/(z-5))/12$. In the ordered basis $x,\eta$
the connection matrix has columns $(a,g)$ and $(Ag/3,-a)$.
The six possible terms of the scalar are $z$ through $z^6$ in
that order. The centres are $-3$ and $-11$. The displacement is
$(-729/11+3)/29=-24/11$ and the ratio of the model scales squared
is $(-21/11)^2$. The elliptic calculation gives $c^2=25$.
Both square roots enter separately.

The two pure rows impose vanishing on $x^5$ at the two centres.
The Fermat conditions are $E_4=0$ and $E_2=E_3$. Their common
kernel with the pure conditions has dimension two. Its coordinates
$u,v$ are the coefficients of $z,z^2$. Both certificates give the
two basis vectors in `kernel` and the period rows on these vectors
in `A` and `B`. Each triple is ordered by $e_3,e_4,e_5$.

## Independent arithmetic

* `rational.py` differentiates rational functions before evaluating
  at either centre. In the fifth symmetric power it starts the dual
  row at $(g z^k,0,0,0,0,0)$ for each $1\leq k\leq6$ and takes 28
  covariant derivatives. It eliminates the four constraints by column
  operations. The entries of `wedge` are the three coefficient
  columns of the cross product of the period rows. Their determinant
  is nonzero in each case. The program checks the fixed minor on
  all 30 projective directions $(1,t)$ and $(0,1)$ and verifies
  that its discriminant is a nonsquare.
* `horizontal.py` solves the two local horizontal equations through
  degree 28. It extracts the negative coefficient of degree 28 of
  the product of $g z^k$ with the transported coefficient of $\eta^5$.
  Its rows `C` come from degrees 28, 57, 86 and 115 of $g z^k H^5$,
  where $H$ is the coefficient of $X^{28}$ in $(X^3+AX+B)^{14}$.
  Row reduction verifies that these span exactly the two pure rows.
  The arrays `E` and `T` give the central Fermat entries and the
  discrepancies at the first mark before the final basis change.
  This program recovers the fixed quadratic by polarization and
  tests its value against the direct minor at all 840 nonzero
  vectors for each sign.

These are two exact Python calculations. Their agreement verifies the
finite identities subject to the formulas above. Neither the actual
scalar nor a global Selmer rank is computed.

## File sizes

The SHA-256 values are in `SHA256SUMS`. Sizes in bytes are 1464 for
`check.py`, 6349 for `horizontal.py`, 3727 for `horizontal.json`, 4706
for `rational.py` and 1872 for `rational.json`.
