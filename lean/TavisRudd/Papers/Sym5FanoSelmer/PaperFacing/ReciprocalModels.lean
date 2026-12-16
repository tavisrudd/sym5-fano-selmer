import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Reciprocal Weierstrass equations

The reciprocal parameter is 729/z. The twist identity is an equality of
Weierstrass equations on the domain z ≠ 0 and z ≠ 5. At z = −11 two
admissible changes of variables over the rationals relate the reciprocal
root equation, the quotient equation and the equation of 176c2.

A change with parameters (u,r,0,0) replaces the original coordinates by
X = u²X' + r and Y = u³Y'. Thus the map from the original curve to the
changed curve has coordinates ((X−r)/u²,Y/u³). The changes are elements
of the group of admissible Weierstrass transformations. All coefficient
identities use symbolic polynomial arithmetic or exact rational arithmetic
checked by the kernel. The degree-three isogeny is outside this calculation.
-/

namespace TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels

open WeierstrassCurve

variable {K : Type*} [Field K]

/-- The root equation R at parameter z, in short Weierstrass form. -/
def root (z : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, -27 * (z - 5)^2 * (z + 3) * (z + 27),
    54 * (z - 5)^3 * (z + 27) * (z^2 + 18*z - 27)⟩

/-- The quotient equation E at parameter z, in short Weierstrass form. -/
def quotient (z : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, -27 * (z - 5)^2 * (z + 27) * (z + 243),
    54 * (z - 5)^3 * (z + 27) * (z^2 - 486*z - 19683)⟩

/-- The multiplier for the short equation. Its second and third
powers scale the linear and constant coefficients respectively. -/
def multiplier (z : K) : K := 9 * (5*z - 729) / (z^2 * (z - 5))

/-- At every parameter with nonzero denominators, the reciprocal root
equation has the coefficients of the quotient equation scaled by the
second and third powers of the multiplier. This also holds as an
equation identity when one of the cubics is singular. -/
theorem reciprocal_coefficients (z : K) (hz : z ≠ 0) (h5 : z ≠ 5) :
    root (729 / z) =
      ⟨0, 0, 0, multiplier z ^ 2 * (quotient z).a₄,
        multiplier z ^ 3 * (quotient z).a₆⟩ := by
  have h : z - 5 ≠ 0 := sub_ne_zero.mpr h5
  ext <;> simp only [root, multiplier, quotient] <;> field_simp <;> ring

/-- The target equation of the curve 176c2 over the rationals. -/
def target : WeierstrassCurve ℚ := ⟨0, -1, 0, -77, 289⟩

/-- The signed square root of the multiplier at −11. The sign fixes
the ordinate of the transported point. -/
def scale : ℚ := -21 / 11

/-- The reciprocal parameter at −11 and the square of the chosen scale. -/
theorem reciprocal_specialization :
    729 / (-11 : ℚ) = -729 / 11 ∧ multiplier (-11 : ℚ) = scale ^ 2 := by
  norm_num [multiplier, scale]

/-- The substitution X = 24²X′ − 192 and Y = 24³Y′. Its inverse sends
(X,Y) on the quotient curve at −11 to ((X+192)/24²,Y/24³) on the target. -/
def targetChange : VariableChange ℚ :=
  ⟨Units.mk0 24 (by norm_num), -192, 0, 0⟩

/-- The substitution X = c²X′ and Y = c³Y′, with c = −21/11. Its inverse
sends (X,Y) on the reciprocal root curve to (X/c²,Y/c³) on E at −11. -/
def reciprocalChange : VariableChange ℚ :=
  ⟨Units.mk0 scale (by norm_num [scale]), 0, 0, 0⟩

/-- The change of scale by 24 and origin shift by −192 transform
the quotient equation at −11 into the equation of 176c2. -/
theorem quotient_to_target : targetChange • quotient (-11 : ℚ) = target := by
  rw [variableChange_def]
  ext <;> norm_num [targetChange, quotient, target]

/-- The signed scaling transforms the reciprocal root equation into
the quotient equation at −11. -/
theorem reciprocal_to_quotient :
    reciprocalChange • root (-729 / 11 : ℚ) = quotient (-11 : ℚ) := by
  rw [← reciprocal_specialization.1, reciprocal_coefficients (-11 : ℚ)
    (by norm_num) (by norm_num), reciprocal_specialization.2, variableChange_def]
  ext <;> norm_num [reciprocalChange, quotient, scale]

/-- All three rational Weierstrass equations are elliptic. -/
theorem elliptic_models :
    target.IsElliptic ∧ (quotient (-11 : ℚ)).IsElliptic ∧
      (root (-729 / 11 : ℚ)).IsElliptic := by
  have ht : target.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero]
    norm_num [target, Δ, b₂, b₄, b₆, b₈]
  have hq : (quotient (-11 : ℚ)).IsElliptic := by
    rw [← inv_smul_smul targetChange (quotient (-11 : ℚ)), quotient_to_target]
    infer_instance
  refine ⟨ht, hq, ?_⟩
  rw [← inv_smul_smul reciprocalChange (root (-729 / 11 : ℚ)), reciprocal_to_quotient]
  infer_instance

end TavisRudd.Papers.Sym5FanoSelmer.ReciprocalModels
