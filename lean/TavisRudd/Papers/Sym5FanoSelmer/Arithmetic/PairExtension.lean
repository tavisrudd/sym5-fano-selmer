import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.IntegralPair
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Lifting a specified part of a basis

Extend the independent residue classes first. Lift only the added
vectors, retaining the two prescribed integral representatives.
The complementary basis need not be empty.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.PairExtension

open IsLocalRing TensorProduct

universe u

variable {R S : Type u} [CommRing R] [AddCommGroup S] [Module R S]

local notation "κ" => IsLocalRing.ResidueField R

/-- Two independent reductions lift to the first summand of an integral
basis of the finite free module. The complement has arbitrary size. -/
theorem extend [IsLocalRing R] [Module.Finite R S] [Module.Free R S] (v : Fin 2 → S)
    (hi : LinearIndependent κ (TensorProduct.mk R κ S 1 ∘ v)) :
    ∃ (J : Type u) (b : Module.Basis (Fin 2 ⊕ J) R S), ∀ i, b (.inl i) = v i := by
  let b := Module.Basis.sumExtend hi
  have left (i : Fin 2) : b (.inl i) = TensorProduct.mk R κ S 1 (v i) := by
    unfold b Module.Basis.sumExtend
    rw [Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
    rfl
  obtain ⟨w,hw⟩ := (TensorProduct.mk_surjective R S κ Ideal.Quotient.mk_surjective).comp_left
    (fun j => b (.inr j))
  let u := Sum.elim v w
  have hu : TensorProduct.mk R κ S 1 ∘ u = ⇑b := by
    funext j
    cases j with
    | inl i => exact (left i).symm
    | inr j => exact congrFun hw j
  letI : Module.FinitePresentation R S := Module.finitePresentation_of_projective R S
  obtain ⟨B,hB⟩ := Module.exists_basis_of_basis_baseChange u
    (by rw [hu]; exact b.linearIndependent)
    (by rw [hu]; exact b.span_eq)
    (Module.Flat.rTensor_preserves_injective_linearMap
      (maximalIdeal R).subtype Subtype.val_injective)
  exact ⟨_,B,fun i => hB (.inl i)⟩

/-- Projection onto the span of the chosen basis vectors splits its
inclusion. Over a domain with torsion-free ambient module this also
gives the nonzero-scalar divisibility test for saturation. -/
theorem split [IsDomain R] [Module.IsTorsionFree R S] {J : Type*}
    (v : Fin 2 → S) (b : Module.Basis (Fin 2 ⊕ J) R S) (hb : ∀ i, b (.inl i) = v i) :
    let P := Submodule.span R (Set.range v)
    (∃ f : S →ₗ[R] P, ∀ y : P, f y.val = y) ∧
    ∀ (a : R), a ≠ 0 → ∀ x : S, a • x ∈ P → x ∈ P := by
  classical
  let P := Submodule.span R (Set.range v)
  let w : Fin 2 → P := fun i => ⟨v i, Submodule.subset_span ⟨i,rfl⟩⟩
  let f := b.constr R (Sum.elim w (fun _ => (0 : P)))
  have fix (x : S) (h : x ∈ P) : (f x).val = x := by
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [← hb i]
      unfold f
      rw [Module.Basis.constr_basis, hb]
      rfl
    | zero => rw [map_zero]; rfl
    | add x y _ _ hx hy => rw [map_add, Submodule.coe_add, hx, hy]
    | smul a x _ hx => rw [map_smul, Submodule.coe_smul_of_tower, hx]
  refine ⟨⟨f,fun y => Subtype.ext (fix _ y.property)⟩, ?_⟩
  intro a ha x h
  have e := fix _ h
  rw [map_smul, Submodule.coe_smul_of_tower] at e
  exact (smul_right_injective S ha e) ▸ (f x).property

end TavisRudd.Papers.Sym5FanoSelmer.PairExtension
