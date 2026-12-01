import TwoAxisHelicoid.CatenoidSpatialFoliation
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology

/-- At the equator of a comparison catenoid, every tangent differential
orthogonal to the horizontal radius annihilates the actual leaf scale.
This places a critical catenoid level at a vertical tangent of a surface. -/
theorem catenoid_equatorial_tangent_is_critical {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (differentiable : DifferentiableAt ℝ X z) (inside : X z∈CatenoidThinCone)
    (height : X z 2=0)
    (tangent : ∀ v : ℂ, X z 0*(fderiv ℝ X z v) 0+X z 1*(fderiv ℝ X z v) 1=0) :
    fderiv ℝ (catenoidLeafScale ∘ X) z=0 := by
  let L := catenoidLeafScale ∘ X
  have positive : 0<L z := (catenoidThinCone_actual_leaf inside).1
  have dL : DifferentiableAt ℝ L z :=
    (catenoidLeafScale_analytic inside).differentiableAt.comp z differentiable
  have dx (j : Fin 3) := (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z
    differentiable.hasFDerivAt
  have da := ((dx 0).pow 2).add ((dx 1).pow 2)
  have quotient : DifferentiableAt ℝ (fun w => X w 2/L w) z := by
    simp only [div_eq_mul_inv]
    exact (dx 2).differentiableAt.mul (dL.inv positive.ne')
  have db := (dL.hasFDerivAt.pow 2).mul
    (quotient.hasFDerivAt.cosh.pow 2)
  have identity : (fun w => (X w 0)^2+(X w 1)^2) =ᶠ[𝓝 z]
      (fun w => (L w)^2*Real.cosh (X w 2/L w)^2) := by
    filter_upwards [differentiable.continuousAt (catenoidThinCone_open.mem_nhds inside)] with w hw
    have equation := (catenoidScale_data hw.1 hw.2).2.2.2
    change L w*Real.cosh (X w 2/L w)=catenoidSpatialRadius (X w) at equation
    rw [←catenoidSpatialRadius_squared,←equation,mul_pow]
  have equal := identity.fderiv_eq (𝕜 := ℝ)
  have firstDerivative := da.fderiv
  have secondDerivative := db.fderiv
  simp only [Function.comp_def,ContinuousLinearMap.proj_apply,Pi.add_def] at firstDerivative
  simp only [Pi.mul_def] at secondDerivative
  rw [firstDerivative,secondDerivative] at equal
  ext v
  have scalar := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) equal
  simp only [_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    height,zero_div,Real.cosh_zero,Real.sinh_zero,zero_smul,
    _root_.zero_apply,mul_zero,one_pow] at scalar
  norm_num [nsmul_eq_mul] at scalar
  have zero : 2*L z*(fderiv ℝ L z v)=0 := by
    nlinarith [tangent v]
  exact (mul_eq_zero.mp zero).resolve_left (mul_pos (by norm_num) positive).ne'

end TwoAxisHelicoid
