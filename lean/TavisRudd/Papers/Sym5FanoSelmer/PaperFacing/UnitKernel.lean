import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Two local forms on four projected units

Use the ordered negatives of the four projected unit classes as coordinates over
the field of seven elements. The two outputs are localization at seven and the
second moment coordinate, in that order. We compute the joint kernel by row
operations in characteristic seven and use rank-nullity on any ambient space
extending the two forms.

The unit basis, the values of the arithmetic forms on it, the interpretation of
the quotient dimension in terms of the class group, and the injection of a
residual Selmer space into the common kernel are inputs to this application.
Only the linear algebra is proved here. The primality of seven and the characteristic identity
are checked by kernel reduction.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.UnitKernel

open Module

local notation "𝕜" => ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Coefficients on the four negative projected units, in order. -/
abbrev Coordinates := 𝕜 × 𝕜 × 𝕜 × 𝕜

/-- The pair of row forms with coefficients (0,2,4,4) and (4,4,1,4) modulo seven. -/
def rows : Coordinates →ₗ[𝕜] (𝕜 × 𝕜) where
  toFun x := (2 * x.2.1 + 4 * x.2.2.1 + 4 * x.2.2.2,
              4 * x.1 + 4 * x.2.1 + x.2.2.1 + 4 * x.2.2.2)
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r x := by
    rcases x with ⟨a, b, c, d⟩
    apply Prod.ext <;> simp only [Prod.smul_mk, RingHom.id_apply, smul_eq_mul] <;>
      ring

private theorem seven_eq_zero : (7 : 𝕜) = 0 := by decide

/-- Any prescribed pair of values can be realized using the first two coordinates alone. -/
theorem rows_surjective : Function.Surjective rows := by
  rintro ⟨u, v⟩
  refine ⟨(2 * v - 4 * u, 4 * u, 0, 0), ?_⟩
  change (2 * (4 * u) + 4 * 0 + 4 * 0, 4 * (2 * v - 4 * u) + 4 * (4 * u) + 0 + 4 * 0) =
    (u, v)
  apply Prod.ext
  · dsimp
    linear_combination u * seven_eq_zero
  · dsimp
    linear_combination v * seven_eq_zero

/-- The first two coefficients are free in the common kernel. They determine
the third as six times the first plus three times the second, and the fourth
equals the first. -/
theorem mem_ker_rows_iff (a b c d : 𝕜) :
    (a, b, c, d) ∈ LinearMap.ker rows ↔ c = 6 * a + 3 * b ∧ d = a := by
  change (2 * b + 4 * c + 4 * d, 4 * a + 4 * b + c + 4 * d) = ((0 : 𝕜), (0 : 𝕜)) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h, k⟩
    constructor
    · linear_combination 5 * h - 5 * k + (2 * a + b - 2 * c) * seven_eq_zero
    · linear_combination 4 * h + 5 * k - (3 * a + 4 * b + 3 * c + 5 * d) * seven_eq_zero
  · rintro ⟨hc, hd⟩
    rw [hc, hd]
    constructor
    · linear_combination (4 * a + 2 * b) * seven_eq_zero
    · linear_combination (2 * a + b) * seven_eq_zero

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

private theorem dim_formula (f : V →ₗ[𝕜] (𝕜 × 𝕜)) (hs : Function.Surjective f) :
    2 + finrank 𝕜 (LinearMap.ker f) = finrank 𝕜 V := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_prod, CommSemiring.finrank_self] at h
  exact h

/-- The two row forms on the four unit coordinates have a two-dimensional common kernel. -/
theorem finrank_ker_rows : finrank 𝕜 (LinearMap.ker rows) = 2 := by
  have h := dim_formula rows rows_surjective
  simp only [Coordinates, finrank_prod, CommSemiring.finrank_self] at h
  exact Nat.add_left_cancel h

/-- If the two forms restrict to the specified rows along a linear embedding
of the four unit coordinates, their common kernel has dimension two plus the
dimension δ of the ambient space modulo the image of that embedding. -/
theorem finrank_ker_eq_two_add (units : Coordinates →ₗ[𝕜] V) (f : V →ₗ[𝕜] (𝕜 × 𝕜))
    (hu : Function.Injective units) (hf : f.comp units = rows)
    (δ : ℕ) (hδ : finrank 𝕜 (V ⧸ LinearMap.range units) = δ) :
    finrank 𝕜 (LinearMap.ker f) = 2 + δ := by
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := rows_surjective y
    exact ⟨units x, (LinearMap.congr_fun hf x).trans hx⟩
  have h := (LinearMap.range units).finrank_quotient_add_finrank
  rw [hδ, LinearMap.finrank_range_of_inj hu] at h
  simp only [Coordinates, finrank_prod, CommSemiring.finrank_self] at h
  have hd := dim_formula f hs
  omega

/-- A space mapping linearly and injectively into the joint kernel has
dimension at most two plus the codimension δ of the embedded unit coordinates,
provided the forms there agree with the specified rows. -/
theorem finrank_le_two_add (units : Coordinates →ₗ[𝕜] V) (f : V →ₗ[𝕜] (𝕜 × 𝕜))
    (hu : Function.Injective units) (hf : f.comp units = rows)
    (δ : ℕ) (hδ : finrank 𝕜 (V ⧸ LinearMap.range units) = δ)
    {S : Type*} [AddCommGroup S] [Module 𝕜 S]
    (i : S →ₗ[𝕜] LinearMap.ker f) (hi : Function.Injective i) :
    finrank 𝕜 S ≤ 2 + δ :=
  (LinearMap.finrank_le_finrank_of_injective hi).trans_eq
    (finrank_ker_eq_two_add units f hu hf δ hδ)

end TavisRudd.Papers.Sym5FanoSelmer.UnitKernel
