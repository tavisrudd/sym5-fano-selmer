import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.Truncation
import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.OnePlace

/-!
# The one-place reciprocity obstruction at 29

The arithmetic inputs are a period of exact valuation a, a fixed loss h,
a clearing exponent b, and local pairings at large depths. The definition
below specifies how a character of the coefficient quotient gives the
global sum of invariants. It allows both the distinguished place and the
local unit to vary with depth. It makes no assertion that such pairings
arise from a Galois class.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.Reciprocity

variable {O : Type*} [CommRing O]

/-- Beyond some threshold, for each n with a + h < en a place w of V
and a unit v are chosen before the character.
For every character taking values in
the 29^n-torsion of ℚ/ℤ, the local invariants have finite support and
sum to zero. Away from w they vanish. At w they evaluate the prescribed
coordinate π^h P after multiplication by 29^b and the local unit.
The comparison with local duality, vanishing at places above 29,
exceptional and unramified contributions away from w, and global
reciprocity are supplied for every such character. Only one detecting
character is used in the contradiction. -/
def tests (V : Type*) (π P : O) (e a h b : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → a + h < e * n →
    ∃ (w : V) (v : Oˣ),
      ∀ χ : (O ⧸ Ideal.span {π ^ (e * n)}) →+ AddCircle (1 : ℚ),
        (∀ y, (29 : ℕ) ^ n • χ y = 0) →
        ∃ (s : Finset V) (inv : V → AddCircle (1 : ℚ)),
          (∀ z ∉ s, inv z = 0) ∧ (∑ z ∈ s, inv z) = 0 ∧
          inv w = χ (Ideal.Quotient.mk (Ideal.span {π ^ (e * n)})
            ((π ^ h * P) * 29 ^ b * ↑v)) ∧ ∀ z, z ≠ w → inv z = 0

/-- In a domain let π be a nonzero nonunit, and let 29 be a unit
times π^e with e positive. A period P which is a unit times π^a
cannot satisfy the one-place tests with fixed losses h and b.
The obstruction applies independently of the curve or base field. -/
theorem exclude [IsDomain O] {V : Type*} {π P : O} {e a h b : ℕ}
    (hπ : π ≠ 0) (hn : ¬ IsUnit π) (he : 0 < e)
    (hp : ∃ u : Oˣ, (29 : O) = π ^ e * ↑u)
    (hP : ∃ u : Oˣ, P = π ^ a * ↑u) :
    ¬ tests V π P e a h b := by
  rintro ⟨n₀, provide⟩
  obtain ⟨n, hn₀, deep⟩ := Truncation.depth e a h b n₀ he
  obtain ⟨w, v, law⟩ := provide n hn₀ (by omega)
  obtain ⟨u, hu⟩ := Truncation.pairing_unit 29 P e a h b hp hP v
  have vanish := OnePlace.zero (29 ^ n) (OnePlace.killed hp n) w
    (Ideal.Quotient.mk (Ideal.span {π ^ (e * n)}) ((π ^ h * P) * 29 ^ b * ↑v)) law
  rw [hu] at vanish
  exact (Truncation.survives hπ hn _ _ u).mpr deep vanish

end TavisRudd.Papers.Sym5FanoSelmer.Reciprocity
