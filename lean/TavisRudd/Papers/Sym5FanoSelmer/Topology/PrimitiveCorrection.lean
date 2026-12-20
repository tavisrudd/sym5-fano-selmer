import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Abel

/-!
# Primitive representatives in a compact lattice

Correcting vectors at a fixed depth form a closed subset of the lattice.
Compactness and separation bound the depth for any nonprincipal cocycle.
Multiplication by a power of 29 embeds the compact lattice in itself,
so the divided representative is continuous. The argument starts with
integral coefficients and assumes no comparison with rational cohomology.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.PrimitiveCorrection

variable {G T : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [CompactSpace T] [T2Space T]

/-- Let G act by additive maps on a compact Hausdorff abelian group T,
continuously in each variable. Assume that multiplication by 29 is
injective and that the subgroups 29ⁿT have trivial intersection.
For a continuous nonprincipal cocycle x there are a depth j, a correcting
vector t and a continuous cocycle z such that x − δt = 29ʲz. Here
δt(g) = ρ(g)t − t. No correction of x works at depth j + 1, and
the reduction of z modulo 29 is nonprincipal. -/
theorem exists_primitive {ρ : G → T →+ T} {x : G → T}
    (hact : ∀ g h t, ρ (g * h) t = ρ g (ρ h t))
    (hcont : ∀ g, Continuous (ρ g)) (horbit : ∀ t, Continuous fun g ↦ ρ g t)
    (hinj : Function.Injective (fun t : T ↦ (29 : ℕ) • t))
    (hsep : ∀ t : T, (∀ j : ℕ, ∃ y : T, (29 ^ j : ℕ) • y = t) → t = 0)
    (hx : Continuous x) (hc : ∀ g h, x (g * h) = x g + ρ g (x h))
    (hn : ¬ ∃ t, ∀ g, x g = ρ g t - t) :
    ∃ (j : ℕ) (t : T) (z : G → T),
      Continuous z ∧ (∀ g h, z (g * h) = z g + ρ g (z h)) ∧
      (∀ g, (29 ^ j : ℕ) • z g = x g - (ρ g t - t)) ∧
      (¬ ∃ u, ∀ g, ∃ y : T, (29 ^ (j + 1) : ℕ) • y = x g - (ρ g u - u)) ∧
      (¬ ∃ u, ∀ g, ∃ y : T, (29 : ℕ) • y = z g - (ρ g u - u)) := by
  classical
  let S (j : ℕ) := {t : T | ∀ g, ∃ y : T, (29 ^ j : ℕ) • y = x g - (ρ g t - t)}
  have closed (j : ℕ) : IsClosed (S j) := by
    change IsClosed {t : T | ∀ g, x g - (ρ g t - t) ∈
      Set.range (fun y : T ↦ (29 ^ j : ℕ) • y)}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun g ↦ (isCompact_range (continuous_nsmul (29 ^ j))).isClosed.preimage
      (continuous_const.sub ((hcont g).sub continuous_id))
  have nested (j : ℕ) : S (j + 1) ⊆ S j := by
    intro t ht g
    obtain ⟨y, hy⟩ := ht g
    exact ⟨29 • y, by simpa only [pow_succ, mul_smul] using hy⟩
  have stop : ∃ j, ¬ (S j).Nonempty := by
    by_contra! all
    obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S nested all (closed 0).isCompact closed
    exact hn ⟨t, fun g ↦ sub_eq_zero.mp (hsep _ fun j ↦ Set.mem_iInter.mp ht j g)⟩
  have start : (S 0).Nonempty := ⟨0, fun g ↦ ⟨_, by rw [pow_zero, one_smul]⟩⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find stop ≠ 0 from fun e ↦ Nat.find_spec stop (e.symm ▸ start))
  have maximal : ¬ (S (j + 1)).Nonempty := by
    change ¬ (S j.succ).Nonempty
    rw [← hj]
    exact Nat.find_spec stop
  obtain ⟨t, ht⟩ : (S j).Nonempty :=
    not_not.mp (Nat.find_min stop (show j < Nat.find stop by omega))
  choose z hz using (show ∀ g, ∃ y : T, (29 ^ j : ℕ) • y = x g - (ρ g t - t) from ht)
  have inj (k : ℕ) : Function.Injective (fun y : T ↦ (29 ^ k : ℕ) • y) := by
    induction k with
    | zero => simp [Function.Injective]
    | succ k ih =>
      intro a b he
      apply hinj
      apply ih
      simpa only [pow_succ, mul_smul] using he
  refine ⟨j, t, z, ?_, ?_, hz, maximal, ?_⟩
  · have emb := (continuous_nsmul (29 ^ j)).isClosedEmbedding (inj j)
    apply emb.isEmbedding.continuous_iff.mpr
    rw [show (fun y : T ↦ (29 ^ j : ℕ) • y) ∘ z = fun g ↦ x g - (ρ g t - t) from funext hz]
    exact hx.sub ((horbit t).sub continuous_const)
  · intro g h
    apply inj j
    simp only [nsmul_add, ← map_nsmul, hz, hc, hact, map_sub]
    abel
  · rintro ⟨u, hu⟩
    apply maximal
    refine ⟨t + (29 ^ j : ℕ) • u, fun g ↦ ?_⟩
    obtain ⟨y, hy⟩ := hu g
    refine ⟨y, ?_⟩
    rw [pow_succ, mul_smul, hy, nsmul_sub, hz, nsmul_sub, map_add, map_nsmul]
    abel

end TavisRudd.Papers.Sym5FanoSelmer.PrimitiveCorrection
