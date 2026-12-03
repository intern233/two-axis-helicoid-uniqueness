import TwoAxisHelicoid.LogarithmicGaussShapeBound
import TwoAxisHelicoid.FiniteGaussDifferentialMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology

/-- A physical bound on the shape operator bounds the derivative of log g on
each level of its real part in the true height chart. -/
theorem shape_bound_controls_log_gauss_in_any_chart {Y : ℂ → Fin 3 → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (reg : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Y w ∧ ConformalCoordinateDerivatives Y w ∧
      immersionComplexCoefficient Y w 2 ≠ 0)
    (dF : DifferentiableAt ℂ F z) (log : immersionGaussMap Y =ᶠ[𝓝 z] fun w => exp (F w))
    {C : ℝ} (shape : ‖fderiv ℝ (euclideanUnitChartNormal Y) z 1‖ ≤
      C * ‖coordinateToEuclidean (fderiv ℝ Y z 1)‖) :
    4 * ‖deriv F z‖ ≤ C * ‖immersionComplexCoefficient Y z 2‖ * (Real.exp (F z).re + Real.exp (-(F z).re))^2 := by
  let g := immersionGaussMap Y
  let p := immersionComplexCoefficient Y
  let L := nullHorizontalMinus (p z)
  let N := coordinateToEuclidean ∘ finiteGaussNormal
  have loc : euclideanUnitChartNormal Y =ᶠ[𝓝 z] N ∘ g := by
    filter_upwards [reg] with w hw
    have hp := immersionComplexCoefficient_null hw.2.1
    have hl := (null_horizontal_nonzero_of_height hp hw.2.2).1
    rw [euclidean_chart_normal_eq_unitCross,(immersionComplexCoefficient_hasFDerivAt hw.1).fderiv]
    apply congrArg (fun a => coordinateToEuclidean a)
    exact (congrArg (fun q => unitCrossNormal (nullRealDerivative q 1) (nullRealDerivative q I))
      (null_in_finite_gauss_chart hp hl)).trans (finiteGaussTriple_oriented_unit_normal _ hl)
  have rc := reg.self_of_nhds
  have hp := immersionComplexCoefficient_null rc.2.1
  have hl : L≠0 := (null_horizontal_nonzero_of_height hp rc.2.2).1
  have d : HasDerivAt g (exp (F z)*deriv F z) z := dF.hasDerivAt.cexp.congr_of_eventuallyEq log
  have hdiff : DifferentiableAt ℂ g z := d.differentiableAt
  have ds : fderiv ℝ g z 1=1*deriv g z :=
    congrArg (fun A : ℂ →L[ℝ] ℂ => A 1) (hdiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have hh : g z*L=p z 2 := div_mul_cancel₀ _ hl
  have gh : ‖g z‖*‖L‖=‖p z 2‖ := (norm_mul _ _).symm.trans (congrArg norm hh)
  have gn : ‖g z‖ = Real.exp (F z).re := (congrArg norm log.self_of_nhds).trans (Complex.norm_exp _)
  have lhs := shape
  change ‖fderiv ℝ (euclideanUnitChartNormal Y) z 1‖ ≤ C * ‖coordinateToEuclidean (fderiv ℝ Y z 1)‖ at lhs
  rw [loc.fderiv_eq,fderiv_comp z (finite_gauss_normal_differentiable _) (hdiff.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply,ds,one_mul,finite_gauss_normal_derivative_norm,d.deriv,norm_mul,norm_exp,
    (immersionComplexCoefficient_hasFDerivAt rc.1).fderiv,physical_speed_in_finite_gauss_chart hp hl,
    mul_one] at lhs
  rw [gn] at gh
  have ex := Real.exp_pos (F z).re
  have eqL : ‖L‖=‖p z 2‖ * (Real.exp (F z).re)⁻¹ := by
    apply mul_left_cancel₀ ex.ne'
    rw [← mul_left_comm, mul_inv_cancel₀ ex.ne',mul_one]
    exact gh
  change 2*(Real.exp (F z).re*‖deriv F z‖)/(1+normSq (g z)) ≤
    C*((1+normSq (g z))/2 * ‖L‖) at lhs
  rw [Complex.normSq_eq_norm_sq,gn,eqL] at lhs
  rw [Real.exp_neg]
  have b := (div_le_iff₀ (by positivity : 0 < 1+(Real.exp (F z).re)^2)).mp lhs
  change 4 * ‖deriv F z‖ ≤ C * ‖p z 2‖ * _
  field_simp [ex.ne'] at b ⊢
  nlinarith only [b]

end TwoAxisHelicoid.Paper
