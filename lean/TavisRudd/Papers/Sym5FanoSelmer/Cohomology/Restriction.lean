import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Restriction of first cohomology with zero fixed module

Use inhomogeneous cocycles t(gh) = g t(h) + t(g). Subtracting the
principal cocycle of a correcting vector on H gives a cocycle whose
values on all of G are fixed by H. The conclusion holds for abstract
group cohomology. The same correcting vector works for continuous
cocycles whenever the action has continuous orbit maps.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.Restriction

open groupCohomology CategoryTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}
    (H : Subgroup G) [H.Normal]

/-- A cocycle vanishing on a normal subgroup H takes values in the
H-fixed module. Compare hg with g times the conjugate of h. -/
theorem fixed (t : cocycles₁ A) (zero : ∀ h ∈ H, t h = 0)
    (g h : G) (hh : h ∈ H) : A.ρ h (t g) = t g := by
  have mul := (mem_cocycles₁_iff t).mp t.property
  have hc : g⁻¹ * h * g ∈ H := Subgroup.Normal.conj_mem' inferInstance h hh g
  calc
    A.ρ h (t g) = t (h * g) := by rw [mul, zero h hh, add_zero]
    _ = t (g * (g⁻¹ * h * g)) := by rw [mul_assoc g⁻¹, mul_inv_cancel_left]
    _ = t g := by rw [mul, zero _ hc, map_zero, zero_add]

/-- If H fixes only zero, the vector y correcting t on H already
corrects t on G. This uses no hypothesis on the subgroup index. -/
theorem correct (noFixed : ∀ a : A, (∀ h ∈ H, A.ρ h a = a) → a = 0)
    (t : cocycles₁ A) (y : A) (hy : ∀ h ∈ H, t h = A.ρ h y - y) :
    ∀ g, t g = A.ρ g y - y := by
  let s : cocycles₁ A := t - ⟨d₀₁ A y, d₀₁_apply_mem_cocycles₁ y⟩
  have zero : ∀ h ∈ H, s h = 0 := fun h hh => sub_eq_zero.mpr (hy h hh)
  intro g
  exact sub_eq_zero.mp (noFixed (s g) (fixed H s zero g))

/-- Restriction H¹(G,A) → H¹(H,A) is injective for a normal subgroup
with zero fixed module. This is the actual restriction morphism with
identity coefficient map. -/
theorem injective (noFixed : ∀ a : A, (∀ h ∈ H, A.ρ h a = a) → a = 0) :
    Function.Injective (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using H1_induction_on with
  | h t =>
    rw [H1π_comp_map_apply, H1π_eq_zero_iff, H1π_eq_zero_iff]
    rintro ⟨y, hy⟩
    have corr : ∀ h ∈ H, t h = A.ρ h y - y :=
      fun h hh => funext_iff.mp hy.symm ⟨h, hh⟩
    exact ⟨y, (funext (correct H noFixed t y corr)).symm⟩

end TavisRudd.Papers.Sym5FanoSelmer.Restriction
