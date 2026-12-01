import TwoAxisHelicoid.CoordinateEnergyApproximation
import TwoAxisHelicoid.PolarAreaDensity

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set MeasureTheory
open scoped ContDiff BigOperators TwoAxisHelicoid.PlateauOperators

def planarMetricDeterminant (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) : ℝ :=
  b z 1 1*b z I I-(b z 1 I)^2

theorem planarMetricDeterminant_continuous
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b) :
    Continuous (planarMetricDeterminant b) := by
  exact (((continuousB.clm_apply continuous_const).clm_apply continuous_const).mul
    ((continuousB.clm_apply continuous_const).clm_apply continuous_const)).sub
      (((continuousB.clm_apply continuous_const).clm_apply continuous_const).pow 2)

/-- Positive definiteness of the actual bilinear metric implies its
Cartesian determinant is strictly positive. -/
theorem planarMetricDeterminant_positive
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v) (z : ℂ) :
    0<planarMetricDeterminant b z := by
  let E := b z 1 1
  let F := b z 1 I
  let G := b z I I
  have positiveE : 0<E := positive z 1 one_ne_zero
  let v : ℂ := (-F) • (1:ℂ)+E • I
  have realV : v.re=-F := by simp [v]
  have imaginaryV : v.im=E := by simp [v]
  have nonzero : v≠0 := by
    intro zero
    have vanishes := congrArg Complex.im zero
    rw [imaginaryV,Complex.zero_im] at vanishes
    exact positiveE.ne' vanishes
  have value : b z v v=E*(E*G-F^2) := by
    rw [complex_bilinear_basis_formula,realV,imaginaryV,symmetric z I 1]
    dsimp [E,F,G]
    ring
  have positiveValue := positive z v nonzero
  rw [value] at positiveValue
  change 0<E*G-F^2
  exact pos_of_mul_pos_right positiveValue positiveE.le

/-- The inverse metric times its volume density, in the real basis
`(1,I)`. These are the actual coefficients of Dirichlet energy. -/
def planarMetricEnergyCoefficients (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    Fin 2 → Fin 2 → ℂ → ℝ :=
  fun i j z => (!![b z I I,-b z 1 I;-b z 1 I,b z 1 1]) i j/
    planarMetricDeterminant b z*metricCartesianAreaDensity b z

def planarMetricJacobiEnergy (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (V f : ℂ → ℝ) : ℝ :=
  coordinateQuadraticEnergy (planarMetricEnergyCoefficients b)
    (fun z => V z*metricCartesianAreaDensity b z) ![1,I] f

theorem planarMetricEnergyCoefficients_continuous
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v) (i j : Fin 2) :
    Continuous (planarMetricEnergyCoefficients b i j) := by
  have determinantNonzero : ∀ z,planarMetricDeterminant b z≠0 :=
    fun z => (planarMetricDeterminant_positive symmetric positive z).ne'
  have numerator : Continuous (fun z => (!![b z I I,-b z 1 I;-b z 1 I,b z 1 1]) i j) := by
    fin_cases i <;> fin_cases j <;> fun_prop
  exact (numerator.div (planarMetricDeterminant_continuous continuousB) determinantNonzero).mul
    (metricCartesianAreaDensity_continuous continuousB)

/-- Inverse-coefficient energy equals the squared norm of the genuine
gradient, whenever the displayed vector satisfies the gradient pairing. -/
theorem planar_metric_energy_gradient_identity
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    {f : ℂ → ℝ} {z grad : ℂ}
    (pairing : ∀ v,b z grad v=fderiv ℝ f z v) :
    (∑ i : Fin 2,∑ j : Fin 2,planarMetricEnergyCoefficients b i j z*
      fderiv ℝ f z (![1,I] i)*fderiv ℝ f z (![1,I] j))=
      b z grad grad*metricCartesianAreaDensity b z := by
  have nonzero := (planarMetricDeterminant_positive symmetric positive z).ne'
  simp only [Fin.sum_univ_two,planarMetricEnergyCoefficients,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [←pairing 1,←pairing I]
  rw [complex_bilinear_basis_formula (b z) grad 1,
    complex_bilinear_basis_formula (b z) grad I,
    complex_bilinear_basis_formula (b z) grad grad]
  simp only [Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    mul_one,mul_zero,zero_mul,add_zero,zero_add,symmetric z I 1]
  field_simp [nonzero]
  unfold planarMetricDeterminant
  ring

theorem planar_metric_stability_extends_to_c1
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (continuousB : Continuous b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    {V : ℂ → ℝ} (continuousV : Continuous V)
    (stable : ∀ f : ℂ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      0≤planarMetricJacobiEnergy b V f)
    {f : ℂ → ℝ} (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) :
    0≤planarMetricJacobiEnergy b V f :=
  coordinate_stability_extends_to_c1 ![1,I]
    (planarMetricEnergyCoefficients_continuous continuousB symmetric positive)
    (continuousV.mul (metricCartesianAreaDensity_continuous continuousB)) stable smooth compact

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_metric_energy_gradient_identity
