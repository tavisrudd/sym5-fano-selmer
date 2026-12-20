import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# Descent by the two quadratic signs

In a vector space where two is invertible, the two projections of a
class under an involution sum to that class. For a rational Selmer group
over a quadratic extension, the two lifts are supplied by restriction
from the original representation and its quadratic twist. The lifting
hypotheses include compatibility with the local conditions. Vanishing
over the ground field and injectivity from the integral group are
independent arithmetic inputs.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.QuadraticSigns

/-- Let an involution act linearly on a vector space over a field of
characteristic different from two. If every fixed vector lifts from
one trivial group and every negated vector lifts from another, the
space and any additive group injecting into it are trivial. Only the
two lifting directions of the restriction comparisons are needed. -/
theorem vanish_of_two_restrictions
    {K W P N Λ : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup W] [Module K W]
    [AddCommGroup P] [AddCommGroup N] [AddCommGroup Λ]
    (σ : W →ₗ[K] W) (hinv : ∀ x, σ (σ x) = x)
    (r : P →+ W) (s : N →+ W)
    (hplus : ∀ y, σ y = y → ∃ z, r z = y)
    (hminus : ∀ y, σ y = -y → ∃ z, s z = y)
    (hp : Subsingleton P) (hn : Subsingleton N)
    (ι : Λ →+ W) (hi : Function.Injective ι) :
    Subsingleton W ∧ Subsingleton Λ := by
  have vanishes (x : W) : x = 0 := by
    obtain ⟨p, ep⟩ := hplus ((2 : K)⁻¹ • (x + σ x)) (by
      rw [map_smul, map_add, hinv, add_comm])
    obtain ⟨n, en⟩ := hminus ((2 : K)⁻¹ • (x - σ x)) (by
      rw [map_smul, map_sub, hinv, ← smul_neg, neg_sub])
    have decomposition : (2 : K)⁻¹ • (x + σ x) + (2 : K)⁻¹ • (x - σ x) = x := by
      rw [← smul_add, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero,
        ← two_smul K, inv_smul_smul₀ (NeZero.ne (2 : K))]
    rw [← decomposition, ← ep, ← en, hp.elim p 0, hn.elim n 0, map_zero, map_zero, add_zero]
  have hw : Subsingleton W := ⟨fun x y ↦ (vanishes x).trans (vanishes y).symm⟩
  exact ⟨hw, ⟨fun x y ↦ hi (hw.elim (ι x) (ι y))⟩⟩

end TavisRudd.Papers.Sym5FanoSelmer.QuadraticSigns
