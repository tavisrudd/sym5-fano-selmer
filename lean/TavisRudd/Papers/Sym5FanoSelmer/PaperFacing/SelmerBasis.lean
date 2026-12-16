import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.ResidualPair
import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.DetectorRows
import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.RationalSeparation
import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.UnitKernel
import TavisRudd.Papers.Sym5FanoSelmer.PaperFacing.UnitIndex
import TavisRudd.Papers.Sym5FanoSelmer.Arithmetic.SevenAdic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The integral basis criterion at seven

The two evaluations at 23 and 97 give the lower bound on the residue
tensor of a finite free seven-adic lattice. An embedding of that tensor
into the kernel of two linear forms gives the upper bound. The forms
restrict to the displayed rows on four negative projected unit classes.
The dimension of the quotient by those four directions is bounded by
the seven-adic valuation of the numerator in the index comparison.

All claims concern an abstract lattice and specified elements. The
identification of the lattice with an integral Selmer group, membership
of cycle classes, arithmetic meaning of the two detector evaluations,
unit and class-group comparisons, index data and analytic enclosures
are inputs. The computations of the detector rows use kernel reduction
on supplied logarithms. The enclosure comparison uses exact arithmetic.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis

open IsLocalRing TensorProduct
open TavisRudd.Papers.Sym5FanoSelmer

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "F" => ZMod 7
attribute [local instance] SevenAdic.residueScalars

/-- The two pairs of transported detector values suffice for independence
of any ordered pair on which two linear forms take those values. -/
theorem independent_of_transport {W : Type*} [AddCommGroup W] [Module F W]
    (v : Fin 2 → W) (a b : W →ₗ[F] F)
    (ha : (a (v 0), a (v 1)) = DetectorRows.row23)
    (hb : (b (v 0), b (v 1)) = DetectorRows.row97) :
    LinearIndependent F v :=
  ResidualPair.independent_of_two_rows v a b
    (ha.trans DetectorRows.row23_eq) (hb.trans DetectorRows.row97_eq)

/-- Suppose the ratio of two positive real quantities is n/d and satisfies
the displayed enclosures. If d divides an index m prime to seven and is
at most 22,776,299, any natural number bounded by the seven-adic valuation
of n vanishes. The valuation bound is the input from the class group. -/
theorem defect_eq_zero (δ n d m : ℕ) (hd : 0 < d) (hb : d ≤ 22_776_299)
    (hdiv : d ∣ m) (hm : ¬ 7 ∣ m) (hδ : δ ≤ padicValNat 7 n)
    (H B : ℝ) (heq : H / B = (n : ℝ) / d)
    (hl : 859331516026000 / 10^15 < H) (hu : H < 859331530319000 / 10^15)
    (bl : 859331523172514 / 10^15 ≤ B) (bu : B ≤ 859331523172515 / 10^15) :
    δ = 0 := by
  have hnd : (n : ℤ) = (d : ℤ) :=
    RationalSeparation.index_eq_of_real_bounds n d (by exact_mod_cast hd)
      (by exact_mod_cast hb) H B (by simpa using heq) hl hu bl bu
  have hnd' : n = d := by exact_mod_cast hnd
  have hn : ¬ 7 ∣ n := fun h => hm (dvd_trans (hnd' ▸ h : 7 ∣ d) hdiv)
  exact Nat.eq_zero_of_le_zero (hδ.trans_eq (padicValNat.eq_zero_of_not_dvd hn))

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- When the four unit coordinates embed with codimension zero and the
forms restrict to the two specified rows, the joint kernel
has dimension two and every space admitting a linear injection into it
has dimension at most two. -/
theorem residual_bound (u : UnitKernel.Coordinates →ₗ[F] V) (f : V →ₗ[F] (F × F))
    (hu : Function.Injective u) (hf : f.comp u = UnitKernel.rows)
    (hδ : Module.finrank F (V ⧸ LinearMap.range u) = 0)
    {W : Type*} [AddCommGroup W] [Module F W]
    (i : W →ₗ[F] LinearMap.ker f) (hi : Function.Injective i) :
    Module.finrank F (LinearMap.ker f) = 2 ∧ Module.finrank F W ≤ 2 :=
  ⟨UnitKernel.finrank_ker_eq_two_add u f hu hf 0 hδ,
   UnitKernel.finrank_le_two_add u f hu hf 0 hδ i hi⟩

/-- For the two given row forms, if the four negative unit coordinates
fill the ambient space, their joint kernel is the span of two displayed
unit combinations. Simultaneously negating the two generators leaves
their span unchanged. -/
theorem unit_plane (u : UnitKernel.Coordinates →ₗ[F] V) (f : V →ₗ[F] (F × F))
    (hf : f.comp u = UnitKernel.rows)
    (hδ : Module.finrank F (V ⧸ LinearMap.range u) = 0) :
    LinearMap.ker f = Submodule.span F {u (1,0,6,1), u (0,1,3,0)} := by
  have hs : Function.Surjective u := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa [hδ] using (LinearMap.range u).finrank_quotient_add_finrank
  have pair (a b : F) :
      a • u (1,0,6,1) + b • u (0,1,3,0) = u (a,b,6*a+3*b,a) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_comm]
  ext x
  rw [Submodule.mem_span_pair]
  constructor
  · intro hx
    obtain ⟨⟨a,b,c,d⟩, rfl⟩ := hs x
    have hmem : (a,b,c,d) ∈ LinearMap.ker UnitKernel.rows := by
      rw [← hf, LinearMap.mem_ker, LinearMap.comp_apply]
      exact LinearMap.mem_ker.mp hx
    obtain ⟨hc, hd⟩ := (UnitKernel.mem_ker_rows_iff a b c d).mp hmem
    rw [hc, hd]
    exact ⟨a, b, pair a b⟩
  · rintro ⟨a,b,rfl⟩
    rw [pair, LinearMap.mem_ker, ← LinearMap.comp_apply, hf]
    exact LinearMap.mem_ker.mp ((UnitKernel.mem_ker_rows_iff _ _ _ _).mpr ⟨rfl,rfl⟩)

variable {S : Type*} [AddCommGroup S] [Module ℤ_[7] S]

/-- The ordered reductions of two integral elements, with coefficients
in the field of seven elements through the residue isomorphism. -/
noncomputable def reduced (v : Fin 2 → S) : Fin 2 → SevenAdic.Reduction S :=
  TensorProduct.mk ℤ_[7] (ResidueField ℤ_[7]) S 1 ∘ v

/-- If the transported evaluations detect the reduced pair and the
reduction embeds in the joint kernel of the two forms, then in
codimension zero the pair spans the indicated unit plane. This
identifies the span without assigning either vector to a specific unit. -/
theorem image_spans_unit_plane (v : Fin 2 → S)
    (a b : SevenAdic.Reduction S →ₗ[F] F)
    (ha : (a (reduced v 0), a (reduced v 1)) = DetectorRows.row23)
    (hb : (b (reduced v 0), b (reduced v 1)) = DetectorRows.row97)
    (u : UnitKernel.Coordinates →ₗ[F] V) (f : V →ₗ[F] (F × F))
    (hu : Function.Injective u) (hf : f.comp u = UnitKernel.rows)
    (hδ : Module.finrank F (V ⧸ LinearMap.range u) = 0)
    (i : SevenAdic.Reduction S →ₗ[F] LinearMap.ker f) (hi : Function.Injective i) :
    Submodule.span F (Set.range ((LinearMap.ker f).subtype ∘ (i ∘ reduced v))) =
      Submodule.span F {u (1,0,6,1), u (0,1,3,0)} := by
  have hind := (independent_of_transport (reduced v) a b ha hb).map' i
    (LinearMap.ker_eq_bot_of_injective hi)
  have dim := (residual_bound u f hu hf hδ i hi).1
  have hspan := hind.span_eq_top_of_card_eq_finrank' (by simp [dim])
  rw [Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_subtype_top]
  exact unit_plane u f hf hδ

/-- An integral ordered basis of length two gives dimension two after
extension of scalars to the seven-adic numbers. -/
theorem rational_dimension (b : Module.Basis (Fin 2) ℤ_[7] S) :
    Module.finrank ℚ_[7] (ℚ_[7] ⊗[ℤ_[7]] S) = 2 := by
  simpa using Module.finrank_eq_card_basis (b.baseChange ℚ_[7])

variable [Module.Finite ℤ_[7] S] [Module.Free ℤ_[7] S]

/-- In a finite free seven-adic module, an ordered pair with the
transported evaluations at 23 and 97 is an
integral basis under the unit, index and enclosure hypotheses below.
The same reduction embeds in the joint kernel. The index comparison
bounds the codimension of the four unit directions by the seven-adic
valuation of n. The conclusion also gives the dimension after tensoring
with the seven-adic numbers. -/
theorem basis_of_detector_and_index_data (v : Fin 2 → S)
    (a b : SevenAdic.Reduction S →ₗ[F] F)
    (ha : (a (reduced v 0), a (reduced v 1)) = DetectorRows.row23)
    (hb : (b (reduced v 0), b (reduced v 1)) = DetectorRows.row97)
    (u : UnitKernel.Coordinates →ₗ[F] V) (f : V →ₗ[F] (F × F))
    (hu : Function.Injective u) (hf : f.comp u = UnitKernel.rows)
    (i : SevenAdic.Reduction S →ₗ[F] LinearMap.ker f) (hi : Function.Injective i)
    (n d m : ℕ) (hd : 0 < d) (hbound : d ≤ 22_776_299)
    (hdiv : d ∣ m) (hm : ¬ 7 ∣ m)
    (hδ : Module.finrank F (V ⧸ LinearMap.range u) ≤ padicValNat 7 n)
    (H B : ℝ) (heq : H / B = (n : ℝ) / d)
    (hl : 859331516026000 / 10^15 < H) (hh : H < 859331530319000 / 10^15)
    (bl : 859331523172514 / 10^15 ≤ B) (bu : B ≤ 859331523172515 / 10^15) :
    (∃ basis : Module.Basis (Fin 2) ℤ_[7] S, ∀ j, basis j = v j) ∧
      Module.finrank ℚ_[7] (ℚ_[7] ⊗[ℤ_[7]] S) = 2 := by
  have hind := independent_of_transport (reduced v) a b ha hb
  have zero := defect_eq_zero _ n d m hd hbound hdiv hm hδ H B heq hl hh bl bu
  have bound := (residual_bound u f hu hf zero i hi).2
  obtain ⟨basis, h⟩ := SevenAdic.basis_of_reduction v hind bound
  exact ⟨⟨basis, h⟩, rational_dimension basis⟩

/-- An index criterion for the specified ordered pair in which neither
positivity nor primality to seven of the denominator is assumed. Take
the denominator to be the index of any subgroup containing lifts of the
four residual classes and their translates. Thus the same argument applies
to an overgroup of the subgroup generated by the eight units.
The two logarithm tables imply the required index properties. -/
theorem basis_of_detector_and_unit_logs
    {C U W : Type*} [AddCommGroup C] [Module.Finite ℤ C]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (G : Submodule ℤ C) (ρ : C →+ U × W)
    (hker : ∀ x, ρ x = 0 → ∃ y : C, (7 : ℤ) • y = x)
    (p : Fin 4 → U) (q : Fin 4 → W)
    (l : U →ₗ[F] (Fin 4 → F)) (r : W →ₗ[F] (Fin 4 → F))
    (hU : Module.finrank F U = 4) (hW : Module.finrank F W = 4)
    (hlp : ∀ i j, l (p i) j = UnitIndex.directLogs i j)
    (hrq : ∀ i j, r (q i) j = UnitIndex.inverseLogs i j)
    (hclasses : ∀ i, ∃ x ∈ G, ρ x = (p i, q i))
    (htranslates : ∀ i, ∃ x ∈ G, ρ x = ((5 : F) • p i, (3 : F) • q i))
    (v : Fin 2 → S) (a b : SevenAdic.Reduction S →ₗ[F] F)
    (ha : (a (reduced v 0), a (reduced v 1)) = DetectorRows.row23)
    (hb : (b (reduced v 0), b (reduced v 1)) = DetectorRows.row97)
    (u : UnitKernel.Coordinates →ₗ[F] V) (f : V →ₗ[F] (F × F))
    (hu : Function.Injective u) (hf : f.comp u = UnitKernel.rows)
    (i : SevenAdic.Reduction S →ₗ[F] LinearMap.ker f) (hi : Function.Injective i)
    (n : ℕ) (hbound : Nat.card (C ⧸ G) ≤ 22_776_299)
    (hδ : Module.finrank F (V ⧸ LinearMap.range u) ≤ padicValNat 7 n)
    (H B : ℝ) (heq : H / B = (n : ℝ) / Nat.card (C ⧸ G))
    (hl : 859331516026000 / 10^15 < H) (hh : H < 859331530319000 / 10^15)
    (bl : 859331523172514 / 10^15 ≤ B) (bu : B ≤ 859331523172515 / 10^15) :
    (∃ basis : Module.Basis (Fin 2) ℤ_[7] S, ∀ j, basis j = v j) ∧
      Module.finrank ℚ_[7] (ℚ_[7] ⊗[ℤ_[7]] S) = 2 := by
  obtain ⟨hfin,hcop⟩ := UnitIndex.index_of_logs G ρ hker p q l r hU hW hlp hrq hclasses htranslates
  have hprime := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mp hcop.symm
  exact basis_of_detector_and_index_data v a b ha hb u f hu hf i hi n
    (Nat.card (C ⧸ G)) _ Nat.card_pos hbound dvd_rfl hprime hδ H B heq hl hh bl bu

end TavisRudd.Papers.Sym5FanoSelmer.SelmerBasis
