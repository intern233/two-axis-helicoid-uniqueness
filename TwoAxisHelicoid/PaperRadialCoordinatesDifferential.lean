import TwoAxisHelicoid.PaperTwoLinesGeometry
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology ContDiff

/-- The logarithmic radius and the direction provide global coordinates
for bounding distances in the metric with line element |dx|/|x|. -/
theorem radial_log_direction_differentials {x:E3} (away:x≠0) (v:E3) :
    ‖fderiv ℝ (fun y:E3=>Real.log ‖y‖) x v‖≤‖v‖/‖x‖ ∧
    ‖fderiv ℝ (fun y:E3=>‖y‖⁻¹ • y) x v‖≤2*(‖v‖/‖x‖) := by
  let D:=fderiv ℝ (fun y:E3=>‖y‖) x
  have xp : 0<‖x‖ := norm_pos_iff.mpr away
  have derivNorm : HasFDerivAt (fun y:E3=>‖y‖) D x :=
    ((contDiffAt_id (𝕜:=ℝ) (n:=1)).norm ℝ away).differentiableAt one_ne_zero |>.hasFDerivAt
  have op : ‖D‖≤1 := norm_fderiv_le_of_lipschitz ℝ lipschitzWith_one_norm (x₀:=x)
  have bound : ‖D v‖≤‖v‖ := (D.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right op (norm_nonneg v))
  have lx := derivNorm.log xp.ne'
  have iv := (hasDerivAt_inv xp.ne').comp_hasFDerivAt x derivNorm
  have ud := iv.smul (hasFDerivAt_id x)
  constructor
  · rw [lx.fderiv]
    change ‖‖x‖⁻¹ * D v‖≤_
    rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr xp.le),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr xp.le)
  · have eq : fderiv ℝ (fun y:E3=>‖y‖⁻¹ • y) x v =
        ‖x‖⁻¹ • v+(-(‖x‖^2)⁻¹*(D v)) • x := by
      exact congrArg (fun T:E3→L[ℝ]E3=>T v) ud.fderiv
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr xp.le),
      norm_mul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    calc
      _ ≤ ‖x‖⁻¹*‖v‖+((‖x‖^2)⁻¹*‖v‖)*‖x‖ := by gcongr
      _ = 2*(‖v‖/‖x‖) := by field_simp;ring

end TwoAxisHelicoid.Paper
