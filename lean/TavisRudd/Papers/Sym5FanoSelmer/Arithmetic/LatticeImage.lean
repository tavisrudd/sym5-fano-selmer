import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.SevenQuotient
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases

/-!
# The rational image of a rank-two lattice

Compute the image using the kernel of the actual map to a discrete
group. The arithmetic identification of that kernel remains an input.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.LatticeImage

open SevenQuotient
open scoped TensorProduct

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {T S : Type*} [AddCommGroup T] [Module ℤ_[7] T] [AddCommGroup S]

/-- With kernel precisely the integral lattice, the range of the
rational comparison map is a pair of additive seven-adic quotients.
The two coordinates come from scalar extension of the given basis. -/
theorem coordinates (b : Module.Basis (Fin 2) ℤ_[7] T)
    (r : (ℚ_[7] ⊗[ℤ_[7]] T) →+ S)
    (kernel : ∀ x, r x = 0 ↔ ∃ t : T, (1 : ℚ_[7]) ⊗ₜ[ℤ_[7]] t = x) :
    Nonempty (r.range ≃+ Coordinate × Coordinate) := by
  let c := (b.baseChange ℚ_[7]).equivFun
  have integral (t : T) (i : Fin 2) :
      c ((1 : ℚ_[7]) ⊗ₜ[ℤ_[7]] t) i = (b.equivFun t i : ℚ_[7]) := by
    simp only [c, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def, PadicInt.algebraMap_apply, mul_one]
  let q : (ℚ_[7] ⊗[ℤ_[7]] T) →+ Coordinate × Coordinate :=
    { toFun := fun x => (project (c x 0), project (c x 1))
      map_zero' := by simp
      map_add' := by intros; simp }
  have onto : Function.Surjective q := by
    rintro ⟨x,y⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    refine ⟨c.symm ![u,v], ?_⟩
    change (project (c (c.symm _) 0), project (c (c.symm _) 1)) = _
    rw [c.apply_symm_apply]
    rfl
  have hz (x : ℚ_[7]) : project x = 0 ↔ x ∈ PadicInt.subring 7 :=
    QuotientAddGroup.eq_zero_iff (N := (PadicInt.subring 7).toAddSubgroup) x
  have equal : r.ker = q.ker := by
    ext x
    change r x = 0 ↔ (project (c x 0), project (c x 1)) = (0,0)
    rw [kernel, Prod.mk.injEq, hz, hz]
    constructor
    · rintro ⟨t, rfl⟩
      rw [integral, integral]
      exact ⟨(b.equivFun t 0).property, (b.equivFun t 1).property⟩
    · rintro ⟨h₀,h₁⟩
      have h (i : Fin 2) : c x i ∈ PadicInt.subring 7 := by
        fin_cases i
        · exact h₀
        · exact h₁
      let z : Fin 2 → ℤ_[7] := fun i => ⟨c x i, h i⟩
      refine ⟨b.equivFun.symm z, c.injective ?_⟩
      funext i
      rw [integral, b.equivFun.apply_symm_apply]
  exact ⟨(QuotientAddGroup.quotientKerEquivRange r).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq equal).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q onto))⟩

end TavisRudd.Papers.Sym5FanoSelmer.LatticeImage
