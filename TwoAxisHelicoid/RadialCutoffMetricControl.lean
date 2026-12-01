import TwoAxisHelicoid.RegularizedRadialCutoff

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex
open scoped TwoAxisHelicoid.PlateauOperators

def radialCutoffGradientCoefficient (R ε : ℝ) (z : ℂ) : ℝ :=
  -2*max (1-regularizedRadius ε z/R) 0/R/regularizedRadius ε z

/-- Uniform radial-gradient bound for the actual C1 cutoff family. -/
theorem radialCutoffGradientCoefficient_bound {R ε : ℝ}
    (positiveR : 0<R) (positiveε : 0<ε) (z : ℂ) :
    |radialCutoffGradientCoefficient R ε z| *‖z‖≤2/R := by
  let ρ := regularizedRadius ε z
  let m := max (1-ρ/R) 0
  have positiveρ : 0<ρ := regularizedRadius_positive positiveε z
  have mNonnegative : 0≤m := le_max_right _ _
  have mBound : m≤1 := max_le (sub_le_self _ (div_nonneg positiveρ.le positiveR.le)) (by norm_num)
  have normBound : ‖z‖≤ρ := regularizedRadius_ge_norm ε z
  have nonpositive : radialCutoffGradientCoefficient R ε z≤0 := by
    change -2*m/R/ρ≤0
    exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) mNonnegative)
        positiveR.le) positiveρ.le
  rw [abs_of_nonpos nonpositive]
  change -(-2*m/R/ρ)*‖z‖≤2/R
  have mn : m*‖z‖≤ρ :=
    (mul_le_mul_of_nonneg_right mBound (norm_nonneg _)).trans (by simpa only [one_mul] using normBound)
  apply (le_div_iff₀ positiveR).2
  have identity : -(-2*m/R/ρ)*‖z‖*R=2*(m*‖z‖)/ρ := by field_simp
  rw [identity]
  exact (div_le_iff₀ positiveρ).mpr (by nlinarith)

theorem regularizedRadialCutoff_derivative_bound {R ε : ℝ}
    (positiveR : 0<R) (positiveε : 0<ε) (z v : ℂ) :
    |fderiv ℝ (regularizedRadialCutoff R ε) z v|≤(2/R)*‖v‖ := by
  rw [(regularizedRadialCutoff_hasFDerivAt R positiveε z).fderiv]
  change |radialCutoffGradientCoefficient R ε z*inner ℝ z v|≤_
  rw [abs_mul]
  calc
    _ ≤ |radialCutoffGradientCoefficient R ε z| *(‖z‖*‖v‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z v) (abs_nonneg _)
    _ = (|radialCutoffGradientCoefficient R ε z| *‖z‖)*‖v‖ := by ring
    _ ≤ (2/R)*‖v‖ := mul_le_mul_of_nonneg_right
      (radialCutoffGradientCoefficient_bound positiveR positiveε z) (norm_nonneg _)

/-- The vector displayed here is the actual gradient for every metric
satisfying Gauss' radial identity, including at the center. -/
theorem regularizedRadialCutoff_metric_gradient
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (gauss : ∀ z v,b z z v=inner ℝ z v) (R : ℝ) {ε : ℝ}
    (positiveε : 0<ε) (z v : ℂ) :
    b z (radialCutoffGradientCoefficient R ε z • z) v=
      fderiv ℝ (regularizedRadialCutoff R ε) z v := by
  rw [(regularizedRadialCutoff_hasFDerivAt R positiveε z).fderiv]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,gauss,innerSL_apply_apply]
  rfl

theorem regularizedRadialCutoff_metric_norm_squared
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (gauss : ∀ z v,b z z v=inner ℝ z v) (R ε : ℝ) (z : ℂ) :
    b z (radialCutoffGradientCoefficient R ε z • z)
      (radialCutoffGradientCoefficient R ε z • z)=
      (radialCutoffGradientCoefficient R ε z)^2*‖z‖^2 := by
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,gauss,real_inner_self_eq_norm_sq]
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regularizedRadialCutoff_derivative_bound
#print axioms TwoAxisHelicoid.regularizedRadialCutoff_metric_gradient
