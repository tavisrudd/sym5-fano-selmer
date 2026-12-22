# Five-adic Selmer basis and anticyclotomic checks

Supplement for the five-adic integral Bloch--Kato Selmer basis, vanishing of
`Sha^{BK}_5`, five-adic leading-term reconciliation, and the anticyclotomic
order-29 transfer arithmetic.

## Replay

Run from this directory:

```sh
make verify
```

This checks `SHA256SUMS` and replays:

1. `screen5.gp` — local Tamagawa order at `11` (`c_{11,5} = 5`), `bnfcertify`
   on `K_5` and `K_{12}`, linearity and ordinary conditions on `U_1[eig2]`
   (rank `2/3`), `11`-unit ordinary, moment, and ramification (`m = 4`)
   conditions on `U_3[eig3]` (rank `3/4`), and nonzero 5th-power residue
   symbols of the unique `M_2` survivor at non-fixed primes (`f = 4, 2, 4`)
   above `q = 353, 599, 617`.
2. `units5_cert.gp` — unconditional `bnfcertify` for `h(K_5) = h(K_{12}) =
   h(K_{12,3}) = 1`, `13/13` mod-5 unit saturation, `I^+ = 1`, regulator-ratio
   agreement, and exhaustive `qfminim(T_2 <= 200)` finding `0` relative units
   in `E_1^-` and `E_3^-`.
3. `hecke5_cert.py` — Hermite-constant index bound `I_1, I_3 <= 3,467,294`
   and 128-bit Arb enclosure of `|L_{K_5}(1, psi)|^2` and
   `h(U_i)/I_i in [1.9999998985, 2.0000001015]`, proving `h(U_i) = 2 I_i` and
   `5 \nmid h(U_1), h(U_3)` (run `make full` to regenerate `hecke5_moments.txt`
   from scratch via `hecke5_moments.gp`).
4. `star5.cpp` + `fano5.py` — exhaustive fixed-line enumeration at
   `q = 353, 599, 617`, producing rows `(0, 4)`, `(2, 3)`, `(4, 0)` mod `5`
   (reproduced byte for byte against `fano5.json`).
5. `check_pair.gp` — inert-prime obstruction at `29` and split anticyclotomic
   primes `q = 1567, 1741, 15139` over `Q(sqrt(-11))`.
