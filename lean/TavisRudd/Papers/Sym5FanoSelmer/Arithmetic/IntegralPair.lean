import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lifting two specified classes over a local ring

Let R be a commutative local ring with residue field k and let S be a
finite free R-module. Reduction means tensoring with k over R, with an
element s sent to 1 ⊗ s. Independence can be detected in any linear image
of this tensor product. A bound on the dimension of the tensor product
itself then permits a lift of the two specified elements to a basis.
No identification with arithmetic cohomology is assumed.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.IntegralPair

open IsLocalRing TensorProduct

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

/-- A pair whose image under a linear map is independent spans the source
when the source has finite dimension at most two. The map need not be
assumed injective. -/
theorem spans_of_independent_image [FiniteDimensional k V] (v : Fin 2 → V)
    (f : V →ₗ[k] W) (hi : LinearIndependent k (f ∘ v))
    (hd : Module.finrank k V ≤ 2) :
    Submodule.span k (Set.range v) = ⊤ := by
  have hv := LinearIndependent.of_comp f hi
  apply hv.span_eq_top_of_card_eq_finrank'
  exact le_antisymm hv.fintype_card_le_finrank (by simpa using hd)

variable {R S : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup S]
    [Module R S] [Module.Finite R S] [Module.Free R S]

local notation "κ" => ResidueField R

/-- In a finite free module over a local ring, two elements form an
ordered basis if their reductions are independent after a linear map and
the residue tensor has dimension at most two. The resulting basis has
the original elements as its vectors, in their given order. -/
theorem basis_of_residual_pair {U : Type*} [AddCommGroup U] [Module κ U]
    (v : Fin 2 → S) (f : (κ ⊗[R] S) →ₗ[κ] U)
    (hi : LinearIndependent κ (f ∘ (TensorProduct.mk R κ S 1 ∘ v)))
    (hd : Module.finrank κ (κ ⊗[R] S) ≤ 2) :
    ∃ b : Module.Basis (Fin 2) R S, ∀ i, b i = v i := by
  letI : Module.FinitePresentation R S := Module.finitePresentation_of_projective R S
  exact Module.exists_basis_of_basis_baseChange v
    (LinearIndependent.of_comp f hi)
    (spans_of_independent_image _ f hi hd)
    (Module.Flat.rTensor_preserves_injective_linearMap
      (maximalIdeal R).subtype Subtype.val_injective)

end TavisRudd.Papers.Sym5FanoSelmer.IntegralPair
