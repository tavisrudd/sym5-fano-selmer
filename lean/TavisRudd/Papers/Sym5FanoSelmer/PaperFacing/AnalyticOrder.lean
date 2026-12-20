import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.LocalConditions
import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.RationalFactor
import TavisRudd.Papers.Sym5FanoSelmer.Analysis.CentralOrder

/-!
# From the one-place obstruction to analytic order two

A nonzero base-change value would give a nonzero automorphic value
by the comparison of local factors. Graph production and independent
pairing laws then yield incompatible tests. The remaining inputs
describe the Artin factorization, numerical enclosures and analytic
properties of the untwisted L-function and its completion. No rank
hypothesis enters this deduction.
-/

open Filter Topology

namespace TavisRudd.Papers.Sym5FanoSelmer.AnalyticOrder

/-- Let B and C denote the base-change and automorphic central values.
Assume that C ≠ 0 produces graphs with period P, a unit times π^a,
and fixed loss h. Independently, suppose that on all global classes
in G n the pairing satisfies the local conditions and global sum law
with exceptional bounds on S independent of n. The predicate above
marks places over 29, and primitive selects places where the paired
class has primitive unramified coordinate.
Here π is a nonzero nonunit and 29 is π^e times a unit, with e positive.
The place type V is arbitrary. Given the displayed comparisons and
enclosures, the rational factor L has a double zero at 3. Both L and g
are analytic at 3. Reflection applies to the germ of gL, with g a
unit there. The arithmetic inputs and interval computations are assumed. -/
theorem order_two {O V : Type*} [CommRing O] [IsDomain O] {π : O} {e : ℕ}
    (hπ : π ≠ 0) (hn : ¬ IsUnit π) (he : 0 < e)
    (hp : ∃ u : Oˣ, (29 : O) = π ^ e * ↑u)
    {B C : ℂ} (compare : B ≠ 0 → C ≠ 0)
    {G : ℕ → Type*} {S : Finset V} {above : V → Prop} {primitive : ℕ → V → Prop}
    {finite unramified : ∀ n, V → G n → Prop}
    {coord : ∀ n, V → G n → O ⧸ Ideal.span {π ^ (e * n)}}
    {inv : ∀ n, G n → ℕ → ((O ⧸ Ideal.span {π ^ (e * n)}) →+ AddCircle (1 : ℚ)) →
      V → AddCircle (1 : ℚ)}
    {bound : V → ℕ}
    (pairing : LocalConditions.laws S above primitive finite unramified coord inv bound)
    (produce : C ≠ 0 → ∃ (P : O) (a h : ℕ), (∃ u : Oˣ, P = π ^ a * ↑u) ∧
      LocalConditions.graphs S above primitive finite unramified coord P a h)
    {L g : ℂ → ℂ} {t₃ t₁₁ t₃₃ : ℂ}
    (factor : B = L 3 * t₃ * t₁₁ * t₃₃)
    (h₃ : t₃.re ∈ Set.Ioo 0.945 0.947)
    (h₁₁ : t₁₁.re ∈ Set.Ioo 5.389 5.392)
    (h₃₃ : t₃₃.re ∈ Set.Ioo 0.383 0.386)
    (hL : AnalyticAt ℂ L 3) (hg : AnalyticAt ℂ g 3) (hg0 : g 3 ≠ 0)
    (heven : ∀ᶠ s in 𝓝 (3 : ℂ), g (6 - s) * L (6 - s) = g s * L s)
    (second : (iteratedDeriv 2 L 3).re ∈ Set.Ioo 40.146611 40.146971) :
    L 3 = 0 ∧ analyticOrderAt L 3 = 2 := by
  have base : B = 0 := by
    by_contra hB
    obtain ⟨P, a, h, hP, classes⟩ := produce (compare hB)
    have tests := LocalConditions.assemble S above primitive finite unramified coord pairing classes
    exact Reciprocity.exclude hπ hn he hp hP tests
  have zero := RationalFactor.isolate factor base h₃ h₁₁ h₃₃
  exact ⟨zero, CentralOrder.order_two hL hg hg0 heven zero
    (RationalFactor.nonzero (by norm_num) second)⟩

end TavisRudd.Papers.Sym5FanoSelmer.AnalyticOrder
