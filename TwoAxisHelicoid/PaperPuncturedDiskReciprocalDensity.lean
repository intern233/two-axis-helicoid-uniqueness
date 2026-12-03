import TwoAxisHelicoid.PaperTwoLinesGeometry
import TwoAxisHelicoid.PaperStableLeafLogRadius
import TwoAxisHelicoid.ConformalChartIntrinsicStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Metric Topology Filter InnerProductSpace Laplacian Matrix
open scoped Topology ContDiff RealInnerProductSpace

theorem spatial_analytic_log_norm {F:ℂ→E3} {z:ℂ} (af:AnalyticAt ℝ F z) (away:F z≠0) :
    AnalyticAt ℝ (fun w=>Real.log ‖F w‖) z := by
  have axis (i:Fin 3) : AnalyticAt ℝ (fun w=>F w i) z :=
    ((EuclideanSpace.proj i : E3→L[ℝ]ℝ).analyticAt _).comp af
  have eq (w:ℂ) : ‖F w‖^2=(F w 0)^2+(F w 1)^2+(F w 2)^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_eq_dot]
    simp only [dotProduct,Fin.sum_univ_three,pow_two]
  have square : AnalyticAt ℝ (fun w=>‖F w‖^2) z := by
    simp_rw [eq]
    exact (((axis 0).pow 2).add ((axis 1).pow 2)).add ((axis 2).pow 2)
  have logSq : AnalyticAt ℝ (fun w=>Real.log (‖F w‖^2)) z := (analyticAt_log (sq_pos_of_pos (norm_pos_iff.mpr away))).comp (f:=fun w:ℂ=>‖F w‖^2) square
  have lift : AnalyticAt ℝ (fun w => (1/2:ℝ)*Real.log (‖F w‖^2)) z := analyticAt_const.mul logSq
  convert lift using 1
  funext w
  rw [Real.log_pow]
  push_cast
  ring

/-- For the conformal reciprocal density R/λ on the actual minimal disk,
both R and λ are taken from the immersed map. -/
theorem harmonic_disk_reciprocal_density_analytic
    {U:Set ℂ} (ou:IsOpen U) {X:ℂ→E3}
    (harm:∀ z∈U,HarmonicAt X z)
    (iso:∀ z∈U,⟪fderiv ℝ X z 1,fderiv ℝ X z I⟫=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)
    (reg:∀ z∈U, Function.Injective (fderiv ℝ X z)) (away:∀ z∈U,X z≠0)
    {z:ℂ} (hz:z∈U) :
    AnalyticAt ℝ (fun w=>‖X w‖/‖fderiv ℝ X w 1‖) z ∧ 0<‖X z‖/‖fderiv ℝ X z 1‖ := by
  have analytic (w:ℂ) (hw:w∈U) : AnalyticAt ℝ X w := by
    have data := (euclidean_coordinate_data_of_harmonic_conformal (harm w hw) (iso w hw)).1
    have ac : AnalyticAt ℝ (surfaceCartesianEquiv ∘ X) w :=
      analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (data j)
    have eq : coordinateToEuclidean ∘ (surfaceCartesianEquiv ∘ X)=X :=
      funext fun y=>surfaceEuclidean_toCartesian (X y)
    rw [←eq];exact (coordinateToEuclidean.analyticAt _).comp ac
  have nV (w:ℂ) (hw:w∈U) : fderiv ℝ X w 1≠0 := fun ze =>
    one_ne_zero (reg w hw (ze.trans (map_zero _).symm))
  have lx := spatial_analytic_log_norm (analytic z hz) (away z hz)
  have lv := spatial_analytic_log_norm (planePartial_analyticAt (analytic z hz) 1) (nV z hz)
  refine ⟨?_,div_pos (norm_pos_iff.mpr (away z hz)) (norm_pos_iff.mpr (nV z hz))⟩
  have good : (fun w=>‖X w‖/‖fderiv ℝ X w 1‖) =ᶠ[𝓝 z]
      (fun w=>Real.exp (Real.log ‖X w‖-Real.log ‖fderiv ℝ X w 1‖)) := by
    filter_upwards [ou.mem_nhds hz] with w hw
    rw [Real.exp_sub,Real.exp_log (norm_pos_iff.mpr (away w hw)),Real.exp_log (norm_pos_iff.mpr (nV w hw))]
  apply (analyticAt_congr good).mpr
  exact (analyticAt_rexp.comp (lx.sub lv))

end TwoAxisHelicoid.Paper
