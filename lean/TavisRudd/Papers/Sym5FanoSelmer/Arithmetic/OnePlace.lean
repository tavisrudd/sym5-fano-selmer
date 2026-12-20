import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.SeparatingCharacter
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# A single exceptional invariant

The coefficient quotient is killed by 29^n at precision en. A character
on that quotient therefore takes values in the corresponding torsion of
the rational circle. Applying the same character at every place leaves
a single summand in the global sum. The hypotheses supply the local
invariant identities and the vanishing of the sum.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.OnePlace

/-- If 29 is π^e times a unit in O, then the additive group modulo
π^(en) is killed by 29^n, including at depth zero. -/
theorem killed {O : Type*} [CommRing O] {π : O} {e : ℕ}
    (hp : ∃ u : Oˣ, (29 : O) = π ^ e * ↑u) (n : ℕ)
    (x : O ⧸ Ideal.span {π ^ (e * n)}) : (29 : ℕ) ^ n • x = 0 := by
  obtain ⟨u, hu⟩ := hp
  let q := Ideal.Quotient.mk (Ideal.span {π ^ (e * n)})
  have hq : q ((29 : O) ^ n) = 0 := by
    rw [hu, mul_pow, ← pow_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  rw [map_pow, map_ofNat] at hq
  rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hq, zero_mul]

/-- Suppose m kills A. For each character with values killed by m,
let the invariants have finite support and sum zero. If at w the
invariant is the character evaluated on x and everywhere else it
vanishes, then x is zero. The support set can depend on the character
and need not be assumed to contain w. -/
theorem zero {A V : Type*} [AddCommGroup A] (m : ℕ)
    (hm : ∀ y : A, m • y = 0) (w : V) (x : A)
    (reciprocity : ∀ χ : A →+ AddCircle (1 : ℚ), (∀ y, m • χ y = 0) →
      ∃ (s : Finset V) (inv : V → AddCircle (1 : ℚ)),
        (∀ v ∉ s, inv v = 0) ∧ (∑ v ∈ s, inv v) = 0 ∧
        inv w = χ x ∧ ∀ v, v ≠ w → inv v = 0) :
    x = 0 := by
  by_contra hx
  obtain ⟨χ, hχ⟩ := SeparatingCharacter.exists_detecting hx
  obtain ⟨s, inv, outside, total, at_w, away⟩ :=
    reciprocity χ (SeparatingCharacter.annihilates_values hm χ)
  rw [Finset.sum_eq_single w (fun v _ hv => away v hv) (outside w), at_w] at total
  exact hχ total

end TavisRudd.Papers.Sym5FanoSelmer.OnePlace
