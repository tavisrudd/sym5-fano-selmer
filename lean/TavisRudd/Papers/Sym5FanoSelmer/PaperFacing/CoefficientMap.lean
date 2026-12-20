import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.TorsionQuotient
import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.PrincipalExtension
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The coefficient map after descent

The image of the local class lives in a module over the truncated
valuation ring. Its order controls the value one may prescribe.
The specialization of the local quotient and the boundary estimate
are inputs. This argument does not construct a Galois representation.
-/

open scoped Pointwise

namespace TavisRudd.Papers.Sym5FanoSelmer.CoefficientMap

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (π : O) (m : ℕ)
    {M : Type*} [AddCommGroup M] [Module (O ⧸ Ideal.span {π ^ m}) M]

/-- A lower bound on every killing power gives containment of the whole
annihilator in the ideal of the corresponding power, including exponent zero. -/
theorem annihilator (hπ : Irreducible π) (d : M) (n : ℕ)
    (bound : ∀ k : ℕ, Ideal.Quotient.mk (Ideal.span {π ^ m}) π ^ k • d = 0 → n ≤ k)
    (r : O ⧸ Ideal.span {π ^ m}) (hr : r • d = 0) :
    Ideal.Quotient.mk (Ideal.span {π ^ m}) π ^ n ∣ r := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ m})
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact dvd_zero _
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  rw [map_mul, map_pow, mul_smul] at hr
  have hk : n ≤ k := by
    apply bound k
    have h := congrArg (fun v : M => q (↑u⁻¹ : O) • v) hr
    change q (↑u⁻¹ : O) • q ↑u • (q π ^ k • d) = q (↑u⁻¹ : O) • (0 : M) at h
    rw [← mul_smul, ← map_mul, Units.inv_mul, map_one, one_smul, smul_zero] at h
    exact h
  rw [map_mul, map_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hk) _

/-- Prescribe π^h₀ times the period P on the descended class. The descent
comparison descend concerns only the uniformizer orbit. Separation hsep holds
throughout C. Here p acts upstairs
as π, a bounds the period loss and J denotes the image of the ideal on C. -/
theorem extend (hπ : Irreducible π) (dₘ : M)
    (P : O ⧸ Ideal.span {π ^ m}) (a h₀ : ℕ)
    (hP : Ideal.Quotient.mk (Ideal.span {π ^ m}) π ^ a ∣ P)
    {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    (Z s p : R) (J : Submodule R C) (d : C)
    (hsep : ∀ v : C, Z • Z • v = 0 → Z • v = 0)
    (hd : Z • d = 0) (hs : ∀ j ∈ J, s • j = 0)
    (test : ∀ k : ℕ, p ^ k • s • d = 0 → m ≤ k + h₀ + a)
    (descend : ∀ k : ℕ, Ideal.Quotient.mk (Ideal.span {π ^ m}) π ^ k • dₘ = 0 →
      p ^ k • d ∈ J ⊔ Z • (⊤ : Submodule R C)) :
    ∃ L : M →ₗ[O ⧸ Ideal.span {π ^ m}] (O ⧸ Ideal.span {π ^ m}),
      L dₘ = Ideal.Quotient.mk (Ideal.span {π ^ m}) π ^ h₀ * P := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ m})
  have kill : q π ^ m = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply PrincipalExtension.prescribe
    (PrincipalExtension.quotient_baer _ (pow_ne_zero m hπ.ne_zero))
  intro r hr
  have bound : ∀ k : ℕ, q π ^ k • dₘ = 0 → m - a - h₀ ≤ k := by
    intro k hk
    have h := TorsionQuotient.loss Z s p J d hsep hd hs m a h₀ test k (descend k hk)
    omega
  have div := annihilator π m hπ dₘ (m - a - h₀) bound r hr
  have H : q π ^ m ∣ r * (q π ^ h₀ * P) := by
    apply dvd_trans (pow_dvd_pow (q π) (show m ≤ m - a - h₀ + (h₀ + a) by omega))
    rw [pow_add, pow_add]
    exact mul_dvd_mul div (mul_dvd_mul dvd_rfl hP)
  rw [kill, zero_dvd_iff] at H
  exact H

end TavisRudd.Papers.Sym5FanoSelmer.CoefficientMap
