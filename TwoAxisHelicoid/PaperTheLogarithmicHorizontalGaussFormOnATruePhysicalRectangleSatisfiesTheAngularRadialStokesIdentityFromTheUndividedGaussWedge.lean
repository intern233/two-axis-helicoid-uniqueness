import TwoAxisHelicoid.PaperAngularIntegralsOfPulledBackHolomorphicOneFormsOnFinitePhysicalSpiralStripsChangeOnlyByTheirTwoRadialBoundaryValues
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set MeasureTheory Filter Function Topology
open scoped Interval ContDiff

theorem a_nonvanishing_horizontal_coordinate_preserves_the_zero_wedge_of_the_gauss_differential_after_logarithmic_division
    (G W:ℂ→ℂ){z:ℂ}(dg:DifferentiableAt ℝ G z)(dw:DifferentiableAt ℝ W z)(nz:W z≠0)
    (wedge:fderiv ℝ G z 1*fderiv ℝ W z I=fderiv ℝ G z I*fderiv ℝ W z 1):
    let F:=fun t=>G t/W t
    fderiv ℝ F z 1*fderiv ℝ W z I=fderiv ℝ F z I*fderiv ℝ W z 1:=by
  intro F
  have df:DifferentiableAt ℝ F z:=by
    dsimp only [F];simp_rw [div_eq_mul_inv]
    exact dg.mul (((contDiffAt_inv ℝ nz (n:=1)).differentiableAt one_ne_zero).comp z dw)
  have prod: F*W=ᶠ[𝓝 z]G:=by
    filter_upwards [dw.continuousAt.eventually_ne nz] with y hy
    exact div_mul_cancel₀ (G y) hy
  have d:∀v:ℂ,fderiv ℝ G z v=F z*fderiv ℝ W z v+W z*fderiv ℝ F z v:=by
    intro v
    rw [←prod.fderiv_eq,(df.hasFDerivAt.mul dw.hasFDerivAt).fderiv]
    rfl
  rw [d 1,d I] at wedge
  apply mul_left_cancel₀ nz
  linear_combination wedge

/-- Exact rectangular Stokes applied to the actual two undivided fields;
no closedness of the quotient is required as a hypothesis. -/
theorem the_change_between_angular_gauss_moments_of_the_true_logarithmic_horizontal_differential_equals_the_difference_of_its_radial_integrals
    (G W:ℂ→ℂ)(a b:ℝ×ℝ)(order:a≤b)
    (hg:∀q∈Icc a b,ContDiffAt ℝ 1 G (Complex.equivRealProdCLM.symm q))
    (hw:∀q∈Icc a b,ContDiffAt ℝ 2 W (Complex.equivRealProdCLM.symm q))
    (nz:∀q∈Icc a b,W (Complex.equivRealProdCLM.symm q)≠0)
    (wedge:∀q∈Icc a b,let z:=Complex.equivRealProdCLM.symm q
      fderiv ℝ G z 1*fderiv ℝ W z I=fderiv ℝ G z I*fderiv ℝ W z 1):
    let E:=Complex.equivRealProdCLM.symm
    let F:=fun t=>G t/W t
    let A:=physicalHolomorphicFormComponent F W I
    let B:=physicalHolomorphicFormComponent F W 1
    (∫ t in a.2..b.2,A (E (b.1,t)))-(∫ t in a.2..b.2,A (E (a.1,t))) =
      (∫ x in a.1..b.1,B (E (x,b.2)))-(∫ x in a.1..b.1,B (E (x,a.2))):=by
  refine the_angular_period_of_a_closed_physical_complex_form_changes_by_its_radial_seam_difference _ _ a b order ?_ hw ?_
  · intro q hq
    simp_rw [div_eq_mul_inv]
    exact (hg q hq).mul ((contDiffAt_inv ℝ (nz q hq)).comp _ ((hw q hq).of_le (m:=1) (by norm_num)))
  · intro q hq
    exact a_nonvanishing_horizontal_coordinate_preserves_the_zero_wedge_of_the_gauss_differential_after_logarithmic_division G W
      ((hg q hq).differentiableAt (by decide)) ((hw q hq).differentiableAt (by decide)) (nz q hq) (wedge q hq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_change_between_angular_gauss_moments_of_the_true_logarithmic_horizontal_differential_equals_the_difference_of_its_radial_integrals
