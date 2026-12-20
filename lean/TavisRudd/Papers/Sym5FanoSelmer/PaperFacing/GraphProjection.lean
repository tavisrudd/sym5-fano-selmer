import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.CoefficientMap
import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.LocalConditions

/-!
# Passing a coefficient functional through the graph construction

At a given depth the arithmetic input describes how an arbitrary
functional acts on the singular coordinate. The choice achieving the
fixed period multiple is made after selecting the place.
-/

open scoped Pointwise

namespace TavisRudd.Papers.Sym5FanoSelmer.GraphProjection

variable {O V : Type*} [CommRing O] {π : O} {e : ℕ}
    {G : ℕ → Type*} (S : Finset V) (above : V → Prop) (primitive : ℕ → V → Prop)
    (finite unramified : ∀ n, V → G n → Prop)
    (coord : ∀ n, V → G n → O ⧸ Ideal.span {π ^ (e * n)})

/-- Before choosing the functional, require the boundary estimate,
separation, descent and the pushout rule for every linear functional.
The pushout rule uses no period or character. Only the depth and
local data vary after fixing the exponents a and h. -/
def inputs (a h : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → a + h < e * n →
    ∃ w : V, w ∉ S ∧ ¬ above w ∧ primitive n w ∧
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (O ⧸ Ideal.span {π ^ (e*n)}) M)
      (R C : Type) (_ : CommRing R) (_ : AddCommGroup C) (_ : Module R C)
      (dₘ : M) (Z s p : R) (J : Submodule R C) (d : C),
      (∀ v : C, Z • Z • v = 0 → Z • v = 0) ∧
      Z • d = 0 ∧ (∀ j ∈ J, s • j = 0) ∧
      (∀ k : ℕ, p ^ k • s • d = 0 → e*n ≤ k + h + a) ∧
      (∀ k : ℕ, Ideal.Quotient.mk (Ideal.span {π ^ (e*n)}) π ^ k • dₘ = 0 →
        p ^ k • d ∈ J ⊔ Z • (⊤ : Submodule R C)) ∧
      ∀ L : M →ₗ[O ⧸ Ideal.span {π ^ (e*n)}] (O ⧸ Ideal.span {π ^ (e*n)}),
        ∃ (v : Oˣ) (x : G n),
          coord n w x = L dₘ * Ideal.Quotient.mk (Ideal.span {π ^ (e*n)}) ↑v ∧
          (∀ z, above z → finite n z x) ∧
          ∀ z, z ≠ w → z ∉ S → ¬ above z → unramified n z x

/-- The period valuation and the boundary estimate give the prescribed
singular coordinate up to one unit at every eligible depth. -/
theorem graphs [IsDomain O] [IsDiscreteValuationRing O] (hπ : Irreducible π)
    {P : O} {a h : ℕ} (hP : ∃ u : Oˣ, P = π ^ a * ↑u)
    (data : inputs S above primitive finite unramified coord a h) :
    LocalConditions.graphs S above primitive finite unramified coord P a h := by
  obtain ⟨n₀, family⟩ := data
  refine ⟨n₀, ?_⟩
  intro n hn depth
  obtain ⟨w, hw, ha, prim, M, iM, mM, R, C, iR, iC, mC, dₘ, Z, s, p, J, d,
    sep, hd, hs, test, descend, push⟩ := family n hn depth
  let q := Ideal.Quotient.mk (Ideal.span {π ^ (e*n)})
  have dvd : q π ^ a ∣ q P := by
    obtain ⟨u, hu⟩ := hP
    exact ⟨q ↑u, by rw [hu, map_mul, map_pow]⟩
  obtain ⟨L, hL⟩ := CoefficientMap.extend π (e*n) hπ dₘ (q P) a h dvd
    Z s p J d sep hd hs test descend
  obtain ⟨v, x, hx, hf, hur⟩ := push L
  refine ⟨w, v, x, hw, ha, prim, ?_, hf, hur⟩
  rw [hx, hL, map_mul, map_mul, map_pow]

end TavisRudd.Papers.Sym5FanoSelmer.GraphProjection
