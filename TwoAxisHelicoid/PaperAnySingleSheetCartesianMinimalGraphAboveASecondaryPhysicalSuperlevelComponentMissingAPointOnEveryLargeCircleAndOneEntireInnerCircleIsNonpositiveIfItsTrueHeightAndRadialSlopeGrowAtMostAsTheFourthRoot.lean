import TwoAxisHelicoid.PaperEverySingleValuedPhysicalMinimalGraphPhaseWithOneMissingPointOnEachProjectedCircleAndAZeroInnerCircleCannotRiseAboveItsFloorUnderQuarterPowerAmplitudeAndTrueRadialSlopeBounds
import TwoAxisHelicoid.PaperTheActualLogarithmicMaterialHeightAndItsCartesianSlopeAgreeWithAnyTrueLocalCartesianGraphThroughTheCanonicalExponentialCoordinate
import TwoAxisHelicoid.PaperTheActualCartesianSlopeOfAPhysicalLogarithmicHeightAndItsFullTurnDifferenceHaveSquaredNormExactlyTheNormalizedLogarithmicGradientSquaredDividedByTheSquaredExponentialRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology ContDiff
/-- The single-sheet energy obstruction stated in the genuine Euclidean
projection plane. It requires bounds only inside the original graph
domain and allows arbitrary extension of the height outside it. -/
theorem an_actual_cartesian_minimal_graph_of_small_physical_slope_with_a_missing_point_on_each_exterior_circle_and_an_entire_missing_inner_circle_cannot_have_positive_height_beyond_that_circle_under_quarter_power_bounds
    {B:Set ℂ}(op:IsOpen B)(u:ℂ→ℝ){T R K:ℝ}(Tp:0<T)(gap:T<R)(kp:0≤K)
    (graph:∀w∈B,AnalyticAt ℝ u w ∧ MinimalGraphEquation u w ∧ ‖utsMgGrad u w‖≤1/2)
    (wall:∀b>0,∀z:ℂ,T<‖exp z‖ → exp z∉B → ∀ᶠ q in 𝓝 z,exp q∈B → u (exp q)≤b)
    (cut:∀r≥R,∃w:ℂ,‖w‖=r ∧ w∉B)(initial:∀w:ℂ,‖w‖=R → w∉B)
    (size:∀z:ℂ,exp z∈B → R≤‖exp z‖ → |u (exp z)|≤K*Real.exp (z.re/4) ∧ |fderiv ℝ (u ∘ exp) z 1|≤K*Real.exp (z.re/4)):
    ∀p∈B,R<‖p‖ → u p≤0:=by
  intro p pB far
  by_contra! pos
  have Rp:=Tp.trans gap
  let A:=Real.log T
  let x₀:=Real.log R
  let h:=u ∘ exp
  let Ω:=exp ⁻¹' B
  have start:A<x₀:=Real.log_lt_log Tp gap
  have logT:Real.exp A=T:=Real.exp_log Tp
  have logR:Real.exp x₀=R:=Real.exp_log Rp
  have good(z:ℂ)(zin:z∈Ω):AnalyticAt ℝ h z ∧ SublinearSepLogMinimal h z:=the_true_logarithmic_minimal_graph_equation_and_analytic_regularity_hold_for_each_exponential_pullback_of_a_classical_analytic_cartesian_minimal_sheet Filter.EventuallyEq.rfl (graph (exp z) zin).1 (graph (exp z) zin).2.1
  have small(z:ℂ)(zin:z∈Ω):(Real.exp (-z.re)*fderiv ℝ h z 1)^2+(Real.exp (-z.re)*fderiv ℝ h z I)^2≤1/4:=by
    have dif:=(good z zin).1.differentiableAt
    have slope:=the_cartesian_slope_of_an_actual_log_height_equals_the_gradient_of_each_local_cartesian_height_through_the_exponential (h:=h) (u:=u) (z:=z) Filter.EventuallyEq.rfl
    have eq:=the_actual_material_cartesian_height_slope_has_squared_norm_equal_to_the_normalized_log_height_gradient_squared_divided_by_the_squared_exponential_radius (h:=h) zero_lt_one z dif
    simp only [div_one] at eq
    rw [slope] at eq
    have pos:0<Real.exp z.re:=Real.exp_pos _
    calc
      _=sublinearSepGradSq h z/(Real.exp z.re)^2:=by rw [Real.exp_neg,sublinearSepGradSq];ring
      _=‖utsMgGrad u (exp z)‖^2:=eq.symm
      _≤(1/2:ℝ)^2:=pow_le_pow_left₀ (norm_nonneg _) (graph _ zin).2.2 2
      _=_:=by norm_num
  let d:=u p/2
  let b:=d/2
  have dp:0<d:=half_pos pos
  have bp:0<b:=half_pos dp
  have no:=a_single_physical_minimal_graph_phase_with_a_missing_point_on_each_circle_and_a_zero_inner_circle_does_not_rise_above_its_raised_floor_under_quarter_power_bounds op u (c:=0) (b:=b) (d:=d) start (half_lt_self dp) dp.le kp (fun z hz=>⟨(good z hz).1.contDiffAt,(good z hz).2⟩) small
    (fun z hz miss=>wall b bp z (by rw [norm_exp,←logT];exact Real.exp_lt_exp.mpr hz) miss)
    (fun x hx=>by
      obtain ⟨w,eq,miss⟩:=cut (Real.exp x) (logR ▸ Real.exp_le_exp.mpr hx)
      have wn:w≠0:=norm_pos_iff.mp (eq ▸ Real.exp_pos x)
      have real:(log w).re=x:=by rw [log_re,eq,Real.log_exp]
      exact ⟨(log w).im,by change exp ⟨x,(log w).im⟩∉B;rw [←real,Complex.eta,exp_log wn];exact miss⟩)
    (fun θ=>initial _ (by rw [norm_exp];exact logR))
    (fun z zΩ large=>by simpa only [sub_zero,comp_apply] using size z zΩ (by rw [norm_exp,←logR];exact Real.exp_le_exp.mpr large))
  have pn:p≠0:=norm_pos_iff.mp (Rp.trans far)
  have owned:exp (log p)∈B:=by rw [exp_log pn];exact pB
  have huge:x₀<(log p).re:=by rw [log_re];exact Real.log_lt_log Rp far
  have q:=no (log p) owned huge
  change u (exp (log p))≤d at q
  rw [exp_log pn] at q
  exact (half_lt_self pos).not_ge q
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_cartesian_minimal_graph_of_small_physical_slope_with_a_missing_point_on_each_exterior_circle_and_an_entire_missing_inner_circle_cannot_have_positive_height_beyond_that_circle_under_quarter_power_bounds
