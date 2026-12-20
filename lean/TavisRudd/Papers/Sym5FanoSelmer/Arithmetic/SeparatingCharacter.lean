import Mathlib.Algebra.Module.CharacterModule

/-!
# Detecting an additive coefficient

The rational circle of period one represents ℚ/ℤ. Its characters separate
the points of any abelian group. When the coefficients are killed by a
power of 29, every value of a detecting character belongs to the same
bounded 29-primary subgroup. The comparison with local Tate duality and
the identification of this subgroup in ℚ₂₉/ℤ₂₉ are separate inputs.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.SeparatingCharacter

/-- For any nonzero element of an abelian group, one additive character
on the entire group has nonzero value at that element. No choice of a
basis or of characters indexed by places is required. -/
theorem exists_detecting {A : Type*} [AddCommGroup A] {x : A} (hx : x ≠ 0) :
    ∃ χ : A →+ AddCircle (1 : ℚ), χ x ≠ 0 := by
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx
  exact ⟨χ, hχ⟩

/-- If a natural number annihilates the coefficient group, it annihilates
every value of every additive character into the rational circle. -/
theorem annihilates_values {A : Type*} [AddCommGroup A] {m : ℕ}
    (hm : ∀ a : A, m • a = 0) (χ : A →+ AddCircle (1 : ℚ)) (a : A) :
    m • χ a = 0 := by
  rw [← map_nsmul, hm, map_zero]

end TavisRudd.Papers.Sym5FanoSelmer.SeparatingCharacter
