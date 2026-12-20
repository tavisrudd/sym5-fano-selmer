import TavisRudd.Papers.Sym5FanoSelmer.Cohomology.OddTorsion
import TavisRudd.Papers.Sym5FanoSelmer.Topology.PrimitiveCorrection

/-!
# A primitive class after restriction

Start with a nonprincipal continuous integral cocycle in a compact
29-adic lattice T. Its quotient A modulo 29 is presented by a continuous
surjection with kernel 29T. If the image of a normal subgroup contains
negation, a primitive representative obtained by division stays
nonprincipal after reduction and restriction. Nonvanishing is proved
even in abstract first cohomology, so a continuous coboundary is excluded
as well. The existence of the integral cocycle, the image and the
comparison with Selmer conditions are hypotheses or external inputs.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.PrimitiveRestriction

open groupCohomology CategoryTheory

universe u

/-- Let G act on the compact Hausdorff lattice T by additive maps
continuous in each variable, with multiplication by 29 injective and
the powers of 29 separating points. Suppose q presents the residual
representation A, and H is normal with an element acting by negation
on A. For a nonprincipal continuous cocycle x, some correction of x
divided by 29^j is a continuous cocycle z whose reduction represents
a nonzero class after restriction to H. There is no index condition. -/
theorem survives {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
    {A : Rep.{u} k G} [TopologicalSpace A]
    {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [CompactSpace T] [T2Space T] {ρ : G → T →+ T} {x : G → T}
    (hact : ∀ g h t, ρ (g * h) t = ρ g (ρ h t))
    (hcont : ∀ g, Continuous (ρ g)) (horbit : ∀ t, Continuous fun g ↦ ρ g t)
    (hinj : Function.Injective (fun t : T ↦ (29 : ℕ) • t))
    (hsep : ∀ t : T, (∀ j : ℕ, ∃ y : T, (29 ^ j : ℕ) • y = t) → t = 0)
    (hx : Continuous x) (hc : ∀ g h, x (g * h) = x g + ρ g (x h))
    (hn : ¬ ∃ t, ∀ g, x g = ρ g t - t)
    (q : T →+ A) (continuous : Continuous q) (onto : Function.Surjective q)
    (kernel : ∀ t, q t = 0 ↔ ∃ y, (29 : ℕ) • y = t)
    (equiv : ∀ g t, q (ρ g t) = A.ρ g (q t))
    (H : Subgroup G) [H.Normal] (minus : ∃ s ∈ H, ∀ a : A, A.ρ s a = -a) :
    ∃ (j : ℕ) (t : T) (z : G → T) (r : cocycles₁ A),
      Continuous z ∧ (∀ g h, z (g * h) = z g + ρ g (z h)) ∧
      (∀ g, (29 ^ j : ℕ) • z g = x g - (ρ g t - t)) ∧
      Continuous (r : G → A) ∧ (∀ g, r g = q (z g)) ∧
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 (H1π A r) ≠ 0 := by
  obtain ⟨j, t, z, hz, law, scale, _, primitive⟩ :=
    PrimitiveCorrection.exists_primitive hact hcont horbit hinj hsep hx hc hn
  let r : cocycles₁ A := ⟨q ∘ z, by
    rw [mem_cocycles₁_iff]
    intro g h
    simp only [Function.comp_apply, law, map_add, equiv, add_comm]⟩
  refine ⟨j, t, z, r, hz, law, scale, continuous.comp hz, fun _ => rfl, ?_⟩
  have killed : ∀ a : A, (29 ^ 1 : ℕ) • a = 0 := by
    intro a
    obtain ⟨y, rfl⟩ := onto a
    rw [pow_one, ← map_nsmul]
    exact (kernel _).mpr ⟨y, rfl⟩
  intro zero
  have trivial : H1π A r = 0 :=
    OddTorsion.injective H 1 killed minus (zero.trans (map_zero _).symm)
  obtain ⟨v, hv⟩ := (H1π_eq_zero_iff r).mp trivial
  obtain ⟨u, rfl⟩ := onto v
  apply primitive
  refine ⟨u, fun g => (kernel _).mp ?_⟩
  rw [map_sub, map_sub, equiv, sub_eq_zero]
  exact congrFun hv.symm g

end TavisRudd.Papers.Sym5FanoSelmer.PrimitiveRestriction
