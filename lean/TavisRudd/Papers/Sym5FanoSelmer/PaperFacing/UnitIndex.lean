import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.Span

/-!
# Two projected logarithm matrices and a unit index

Work additively. The two residual character spaces have dimension four over
the field of seven elements. In each matrix the rows correspond to the
negatives of the projected unit classes and the columns to the four places.
The matrices are supplied as data. Their determinants and the separation
of the two characters are checked by arithmetic in the kernel.

For a finitely generated abelian group the determinant trick turns
surjectivity of multiplication by seven into an annihilator congruent
to one modulo seven. This implies finiteness and rules out elements of
order seven. Applying this to the quotient avoids choosing integral
eigenvectors. The identification of the character spaces, the reduction
map and the evaluation of the arithmetic logarithms remain hypotheses.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.UnitIndex

local notation "F" => ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Four logarithms of each negative projection for the character of value five. -/
def directLogs : Matrix (Fin 4) (Fin 4) F :=
  !![0,4,1,4; 4,5,5,5; 4,0,2,2; 6,0,2,5]

/-- The matrix obtained with inverse character weights at the same places. -/
def inverseLogs : Matrix (Fin 4) (Fin 4) F :=
  !![2,3,1,6; 2,6,2,6; 3,5,1,6; 5,5,1,4]

/-- The first matrix has determinant three modulo seven. -/
theorem direct_det : directLogs.det = 3 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  decide

/-- The inverse character matrix has determinant four modulo seven. -/
theorem inverse_det : inverseLogs.det = 4 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  decide

variable {V W : Type*} [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- Four classes span a four-dimensional space if a linear evaluation
sends them to the rows of a nonsingular matrix. -/
theorem span_of_logs [FiniteDimensional F V] (v : Fin 4 → V) (f : V →ₗ[F] (Fin 4 → F))
    (A : Matrix (Fin 4) (Fin 4) F) (hdim : Module.finrank F V = 4)
    (heval : ∀ i j, f (v i) j = A i j) (hdet : A.det ≠ 0) :
    Submodule.span F (Set.range v) = ⊤ := by
  have he : f ∘ v = fun i => A i := funext fun i => funext (heval i)
  have hi : LinearIndependent F v := LinearIndependent.of_comp f
    (by rw [he]; exact Matrix.linearIndependent_rows_of_det_ne_zero hdet)
  exact hi.span_eq_top_of_card_eq_finrank' (by simp [hdim])

/-- The two translates of each class generate both projections.
The projector on the first character is twice the identity plus
four times the action of the chosen generator. -/
theorem projections (S : Submodule F (V × W)) (v : V) (w : W)
    (hu : (v,w) ∈ S) (hs : ((5 : F) • v, (3 : F) • w) ∈ S) :
    (v,0) ∈ S ∧ (0,w) ∈ S := by
  have hv : (v,0) ∈ S := by
    have h := S.add_mem (S.smul_mem (2 : F) hu) (S.smul_mem (4 : F) hs)
    convert h using 1
    apply Prod.ext
    · change v = (2 : F) • v + (4 : F) • (5 : F) • v
      rw [← mul_smul, ← add_smul, show (2 : F) + 4 * 5 = 1 by decide, one_smul]
    · change (0 : W) = (2 : F) • w + (4 : F) • (3 : F) • w
      rw [← mul_smul, ← add_smul, show (2 : F) + 4 * 3 = 0 by decide, zero_smul]
  exact ⟨hv, by simpa using S.sub_mem hu hv⟩

variable [FiniteDimensional F V] [FiniteDimensional F W]

/-- The two logarithm tables together force any subspace containing
the classes and their translates to contain the whole reduction. -/
theorem full_image (S : Submodule F (V × W)) (v : Fin 4 → V) (w : Fin 4 → W)
    (f : V →ₗ[F] (Fin 4 → F)) (g : W →ₗ[F] (Fin 4 → F))
    (hV : Module.finrank F V = 4) (hW : Module.finrank F W = 4)
    (hf : ∀ i j, f (v i) j = directLogs i j)
    (hg : ∀ i j, g (w i) j = inverseLogs i j)
    (hu : ∀ i, (v i,w i) ∈ S)
    (hs : ∀ i, ((5 : F) • v i, (3 : F) • w i) ∈ S) : S = ⊤ := by
  have hv := span_of_logs v f directLogs hV hf (by rw [direct_det]; decide)
  have hw := span_of_logs w g inverseLogs hW hg (by rw [inverse_det]; decide)
  have left : ⊤ ≤ S.comap (LinearMap.inl F V W) := by
    rw [← hv, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (projections S _ _ (hu i) (hs i)).1
  have right : ⊤ ≤ S.comap (LinearMap.inr F V W) := by
    rw [← hw, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (projections S _ _ (hu i) (hs i)).2
  apply top_unique
  rintro ⟨x,y⟩ _
  have hx : (x,0) ∈ S := left (Submodule.mem_top (x := x))
  have hy : (0,y) ∈ S := right (Submodule.mem_top (x := y))
  simpa using S.add_mem hx hy

/-- A finitely generated abelian group divisible by seven is finite
with cardinality prime to seven. -/
theorem finite_coprime (Q : Type*) [AddCommGroup Q] [Module.Finite ℤ Q]
    (h : Function.Surjective (fun x : Q => (7 : ℤ) • x)) :
    Finite Q ∧ Nat.Coprime (Nat.card Q) 7 := by
  have hle : (⊤ : Submodule ℤ Q) ≤ Ideal.span {(7 : ℤ)} • (⊤ : Submodule ℤ Q) := by
    intro y _
    obtain ⟨x, rfl⟩ := h y
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (7 : ℤ))
      (Submodule.mem_top : x ∈ (⊤ : Submodule ℤ Q))
  obtain ⟨r, hr, ha⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _ Module.Finite.fg_top hle
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hr
  have hr0 : r ≠ 0 := by omega
  haveI hfin : Finite Q := Module.finite_of_fg_torsion Q
    (fun x => ⟨⟨r,mem_nonZeroDivisors_of_ne_zero hr0⟩, ha x (by simp)⟩)
  refine ⟨hfin, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr ?_)⟩
  intro h7
  letI := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card] at h7
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card 7 h7
  have hx' : (addOrderOf x : ℤ) ∣ r := addOrderOf_dvd_iff_zsmul_eq_zero.mpr (ha x (by simp))
  rw [hx] at hx'
  obtain ⟨u,hu⟩ := hx'
  omega

variable {C : Type*} [AddCommGroup C] [Module.Finite ℤ C]

/-- Suppose the classes and their translates come from a subgroup of
a finitely generated abelian group. If the kernel of reduction consists
of multiples of seven and the two evaluations have the specified tables,
the subgroup has finite index prime to seven. The reduction need not be
assumed surjective. The tables force surjectivity on the subgroup. -/
theorem index_of_logs (G : Submodule ℤ C) (ρ : C →+ V × W)
    (hker : ∀ x, ρ x = 0 → ∃ y : C, (7 : ℤ) • y = x)
    (v : Fin 4 → V) (w : Fin 4 → W)
    (f : V →ₗ[F] (Fin 4 → F)) (g : W →ₗ[F] (Fin 4 → F))
    (hV : Module.finrank F V = 4) (hW : Module.finrank F W = 4)
    (hf : ∀ i j, f (v i) j = directLogs i j)
    (hg : ∀ i j, g (w i) j = inverseLogs i j)
    (hu : ∀ i, ∃ a ∈ G, ρ a = (v i, w i))
    (hs : ∀ i, ∃ a ∈ G, ρ a = ((5 : F) • v i, (3 : F) • w i)) :
    Finite (C ⧸ G) ∧ Nat.Coprime (Nat.card (C ⧸ G)) 7 := by
  let S := AddSubgroup.toZModSubmodule 7 (G.toAddSubgroup.map ρ)
  have hS : S = ⊤ := full_image S v w f g hV hW hf hg hu hs
  letI : Module.Finite ℤ (C ⧸ G) := Module.Finite.of_surjective G.mkQ G.mkQ_surjective
  apply finite_coprime
  intro q
  obtain ⟨x,rfl⟩ := G.mkQ_surjective q
  have hx : ρ x ∈ S := by rw [hS]; exact Submodule.mem_top
  change ∃ a ∈ G, ρ a = ρ x at hx
  obtain ⟨a, ha, he⟩ := hx
  obtain ⟨y,hy⟩ := hker (x - a) (by rw [map_sub, he, sub_self])
  have ha0 : G.mkQ a = 0 := Submodule.Quotient.mk_eq_zero G |>.mpr ha
  refine ⟨G.mkQ y, ?_⟩
  change (7 : ℤ) • G.mkQ y = G.mkQ x
  rw [← map_smul, hy, map_sub, ha0, sub_zero]

end TavisRudd.Papers.Sym5FanoSelmer.UnitIndex
