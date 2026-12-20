import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Extending a prescribed cyclic value

An ideal of a nonzero principal quotient lifts to an ideal containing
the modulus. The complementary factor of the modulus forces the image
of the generator to be divisible by that generator. This proves the
ideal criterion without assuming that the source module is free.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.PrincipalExtension

/-- A quotient of a principal ideal domain by a nonzero element satisfies
Baer's criterion over itself, including when the modulus is a unit. -/
theorem quotient_baer {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    (t : O) (ht : t ≠ 0) :
    Module.Baer (O ⧸ Ideal.span {t}) (O ⧸ Ideal.span {t}) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  have zero : ∀ z : O, q z = 0 ↔ t ∣ z :=
    fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  intro I g
  let J := Ideal.comap q I
  let a := Submodule.IsPrincipal.generator J
  have ha : q a ∈ I := Submodule.IsPrincipal.generator_mem J
  have hmem : t ∈ J := show q t ∈ I by rw [(zero t).mpr dvd_rfl]; exact I.zero_mem
  obtain ⟨b, hb⟩ : a ∣ t := (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp hmem
  have hb0 : b ≠ 0 := by
    intro h
    exact ht (by rw [hb, h, mul_zero])
  let v : I := ⟨q a, ha⟩
  have hv : q b • v = 0 := by
    apply Subtype.ext
    change q b * q a = 0
    rw [← map_mul, mul_comm, ← hb, (zero t).mpr dvd_rfl]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (g v)
  change q y = g v at hy
  have hdiv : t ∣ b * y := by
    apply (zero _).mp
    rw [map_mul, hy, ← smul_eq_mul, ← map_smul, hv, map_zero]
  rw [hb, mul_comm a b] at hdiv
  obtain ⟨c, hc⟩ := (mul_dvd_mul_iff_left hb0).mp hdiv
  refine ⟨LinearMap.toSpanSingleton _ _ (q c), ?_⟩
  intro x hx
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨d, hd⟩ : a ∣ z := (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp hx
  have hz : (⟨q z, hx⟩ : I) = q d • v := by
    apply Subtype.ext
    change q z = q d * q a
    rw [hd, map_mul, mul_comm]
  change q z * q c = g ⟨q z, hx⟩
  rw [hz, map_smul, ← hy, smul_eq_mul, hc, hd, map_mul, map_mul, mul_comm (q a) (q d),
    mul_assoc]

/-- Annihilator containment makes the prescribed value well defined on
the cyclic submodule. Baer's criterion then extends it to the whole module. -/
theorem prescribe {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (baer : Module.Baer A A) (d : M) (y : A) (h : ∀ a : A, a • d = 0 → a * y = 0) :
    ∃ L : M →ₗ[A] A, L d = y := by
  let f := LinearMap.toSpanSingleton A M d
  let g := LinearMap.toSpanSingleton A A y
  have hk : LinearMap.ker f ≤ LinearMap.ker g := fun a ha =>
    LinearMap.mem_ker.mpr (h a (LinearMap.mem_ker.mp ha))
  obtain ⟨L, hL⟩ := baer.extension_property ((LinearMap.ker f).liftQ f le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker f).liftQ g hk)
  refine ⟨L, ?_⟩
  have H := DFunLike.congr_fun hL (Submodule.Quotient.mk (1 : A))
  change L ((1 : A) • d) = (1 : A) • y at H
  simpa only [one_smul] using H

end TavisRudd.Papers.Sym5FanoSelmer.PrincipalExtension
