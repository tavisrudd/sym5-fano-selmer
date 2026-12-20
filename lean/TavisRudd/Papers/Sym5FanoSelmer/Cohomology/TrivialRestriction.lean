import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Data.ZMod.Basic

/-!
# A restriction with nonzero kernel

For the cyclic group of order 29 acting trivially on the field with
29 elements, the identity additive map represents a nonzero cocycle
class which becomes zero on the trivial subgroup.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.TrivialRestriction

open groupCohomology CategoryTheory

/-- Restricting the trivial module of order 29 from the cyclic group
of order 29 to its identity subgroup fails to detect all classes.
Here the fixed module is the whole coefficient module. -/
theorem kernel :
    ∃ x : H1 (Rep.trivial (ZMod 29) (Multiplicative (ZMod 29)) (ZMod 29)),
      x ≠ 0 ∧ groupCohomology.map (⊥ : Subgroup (Multiplicative (ZMod 29))).subtype
        (𝟙 (Rep.res (⊥ : Subgroup (Multiplicative (ZMod 29))).subtype
          (Rep.trivial (ZMod 29) (Multiplicative (ZMod 29)) (ZMod 29)))) 1 x = 0 := by
  let A := Rep.trivial (ZMod 29) (Multiplicative (ZMod 29)) (ZMod 29)
  let H : Subgroup (Multiplicative (ZMod 29)) := ⊥
  change ∃ x : H1 A, x ≠ 0 ∧ groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x = 0
  let t : cocycles₁ A := ⟨fun g => g.toAdd, by
    rw [mem_cocycles₁_iff]
    intro g h
    change g.toAdd + h.toAdd = h.toAdd + g.toAdd
    exact add_comm _ _⟩
  refine ⟨H1π A t, ?_, ?_⟩
  · rw [Ne, H1π_eq_zero_iff]
    rintro ⟨y, hy⟩
    have eq := congrFun hy (Multiplicative.ofAdd 1)
    change (y : ZMod 29) - y = 1 at eq
    rw [sub_self] at eq
    exact (by decide : (0 : ZMod 29) ≠ 1) eq
  · rw [H1π_comp_map_apply, H1π_eq_zero_iff]
    refine ⟨0, ?_⟩
    funext h
    have he : h.val = 1 := h.property
    change (0 : ZMod 29) - 0 = h.val.toAdd
    rw [he, sub_self]
    rfl

end TavisRudd.Papers.Sym5FanoSelmer.TrivialRestriction
