import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.DetectorDepth
import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.AnalyticOrder
import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.GraphProjection

/-!
# From boundary and pushout comparisons to the central order

The coefficient loss is fixed before choosing any depth. The local
pairing laws apply to every class independently of the graph data.
-/

open Filter Topology

namespace TavisRudd.Papers.Sym5FanoSelmer.DirectOrder

/-- The test at 71 forces full order at every depth under the
coefficient comparisons. Given full order and a nonzero automorphic
value, require the period and the data before projection. The local laws,
Artin factorization and analytic inputs force order two over the
rational field. No class with a prescribed coordinate is assumed. -/
theorem order_two {O V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {e : ℕ}
    (hπ : Irreducible π) (he : 0 < e)
    (hp : ∃ u : Oˣ, (29 : O) = π ^ e * ↑u)
    {L g : ℂ → ℂ} {t₃ t₁₁ t₃₃ : ℂ}
    (heven : ∀ᶠ s in 𝓝 (3 : ℂ), g (6 - s) * L (6 - s) = g s * L s)
    {H A : Type*} [AddCommGroup H] [AddCommGroup A]
    (x : H) (test : H →+ ZMod 29) (value : test x = 3)
    (res : H →+ A) (cor : A →+ H) (degree : cor (res x) = (4 : ℕ) • x)
    {D : ℕ → Type*} [∀ n, AddCommGroup (D n)]
    (z : ∀ n, D n) (inc : ∀ n, A →+ D n) (inj : ∀ n, Function.Injective (inc n))
    (compatible : ∀ n, inc n (res x) = (29^n : ℕ) • z n)
    (kill : ∀ n, (29^(n+1) : ℕ) • z n = 0)
    {B C : ℂ} (compare : B ≠ 0 → C ≠ 0)
    {G : ℕ → Type*} {S : Finset V} {above : V → Prop} {primitive : ℕ → V → Prop}
    {finite unramified : ∀ n, V → G n → Prop}
    {coord : ∀ n, V → G n → O ⧸ Ideal.span {π ^ (e * n)}}
    {inv : ∀ n, G n → ℕ → ((O ⧸ Ideal.span {π ^ (e * n)}) →+ AddCircle (1 : ℚ)) →
      V → AddCircle (1 : ℚ)}
    {bound : V → ℕ}
    (pairing : LocalConditions.laws S above primitive finite unramified coord inv bound)
    (produce : C ≠ 0 → (∀ n, addOrderOf (z n) = 29^(n+1)) → ∃ (P : O) (a h : ℕ), (∃ u : Oˣ, P = π ^ a * ↑u) ∧
      GraphProjection.inputs S above primitive finite unramified coord a h)
    (factor : B = L 3 * t₃ * t₁₁ * t₃₃)
    (h₃ : t₃.re ∈ Set.Ioo 0.945 0.947)
    (h₁₁ : t₁₁.re ∈ Set.Ioo 5.389 5.392)
    (h₃₃ : t₃₃.re ∈ Set.Ioo 0.383 0.386)
    (hL : AnalyticAt ℂ L 3) (hg : AnalyticAt ℂ g 3) (hg0 : g 3 ≠ 0)
    (second : (iteratedDeriv 2 L 3).re ∈ Set.Ioo 40.146611 40.146971) :
    L 3 = 0 ∧ analyticOrderAt L 3 = 2 := by
  refine AnalyticOrder.order_two hπ.ne_zero hπ.not_isUnit he hp compare pairing ?_
    factor h₃ h₁₁ h₃₃ hL hg hg0 heven second
  intro hc
  obtain ⟨P, a, h, hP, data⟩ := produce hc
    (DetectorDepth.full x test value res cor degree z inc inj compatible kill)
  exact ⟨P, a, h, hP,
    GraphProjection.graphs S above primitive finite unramified coord hπ hP data⟩

end TavisRudd.Papers.Sym5FanoSelmer.DirectOrder
