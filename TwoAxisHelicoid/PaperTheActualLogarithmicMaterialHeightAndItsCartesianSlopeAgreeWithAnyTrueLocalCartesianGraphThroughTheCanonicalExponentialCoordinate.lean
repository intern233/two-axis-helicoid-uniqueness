import TwoAxisHelicoid.PaperTheActualCartesianSlopeOfAPhysicalLogarithmicHeightAndItsFullTurnDifferenceHaveSquaredNormExactlyTheNormalizedLogarithmicGradientSquaredDividedByTheSquaredExponentialRadius
import TwoAxisHelicoid.PaperTheActualPointwiseZeroMeanCurvatureOfALogarithmicMaterialGraphImpliesTheLogarithmicMinimalGraphEquationArbitrarilyCloseToItsConeBoundary
import TwoAxisHelicoid.UTSMinimalGraphGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology ContDiff
theorem the_true_unit_logarithmic_projection_has_a_continuous_local_two_sided_inverse_in_a_whole_neighborhood
    (z:ℂ):let K:=materialHorizontalLogInverse 1 z
      K (exp z)=z ∧ (∀ᶠ y in 𝓝 (exp z),ContinuousAt K y) ∧
      (exp ∘ K)=ᶠ[𝓝 (exp z)] id ∧ (K ∘ exp)=ᶠ[𝓝 z] id:=by
  intro K
  obtain ⟨_,atZ,_,_,right,left⟩:=the_true_logarithmic_horizontal_projection_has_a_canonical_two_sided_inverse_germ_and_cartesian_derivative (R:=1) (by norm_num) z
  have E:materialHorizontalLogProjection 1=exp:=by funext t;simp [materialHorizontalLogProjection]
  rw [E] at atZ right left
  refine ⟨atZ,?_,right,left⟩
  let q:=exp z
  have near:∀ᶠ y in 𝓝 q,y/q∈slitPlane:=by
    have ok:q/q∈slitPlane:=by rw [div_self (exp_ne_zero _)];simp
    exact ((continuous_id.div_const q).continuousAt) (isOpen_slitPlane.mem_nhds ok)
  filter_upwards [near] with y vy
  change ContinuousAt (fun v:ℂ=>z+log (v/materialHorizontalLogProjection 1 z)) y
  rw [E];exact continuousAt_const.add (ContinuousAt.comp (g:=log) (f:=fun v:ℂ=>v/q) (x:=y) (continuousAt_clog vy) (continuous_id.div_const q).continuousAt)

theorem the_cartesian_slope_of_an_actual_log_height_equals_the_gradient_of_each_local_cartesian_height_through_the_exponential
    {h u:ℂ→ℝ}{z:ℂ}(equal:h=ᶠ[𝓝 z] u ∘ exp):
    materialCartesianSlopeOfLogHeight h 1 z=utsMgGrad u (exp z):=by
  obtain ⟨atZ,cc,right,_⟩:=the_true_unit_logarithmic_projection_has_a_continuous_local_two_sided_inverse_in_a_whole_neighborhood z
  let K:=materialHorizontalLogInverse 1 z
  have ck:Tendsto K (𝓝 (exp z)) (𝓝 z):=by simpa only [atZ] using cc.self_of_nhds.tendsto
  have g:h ∘ K=ᶠ[𝓝 (exp z)] u:=by
    filter_upwards [equal.comp_tendsto ck,right] with w hw rv
    change h (K w)=u (exp (K w)) at hw
    change exp (K w)=w at rv
    rwa [rv] at hw
  have base:materialHorizontalLogProjection 1 z=exp z:=by simp [materialHorizontalLogProjection]
  unfold materialCartesianSlopeOfLogHeight utsMgGrad
  rw [base,g.fderiv_eq]

theorem the_true_logarithmic_minimal_graph_equation_and_analytic_regularity_hold_for_each_exponential_pullback_of_a_classical_analytic_cartesian_minimal_sheet
    {h u:ℂ→ℝ}{z:ℂ}(equal:h=ᶠ[𝓝 z] u ∘ exp)(au:AnalyticAt ℝ u (exp z))
    (minimal:MinimalGraphEquation u (exp z)):
    AnalyticAt ℝ h z ∧ SublinearSepLogMinimal h z:=by
  have ae:AnalyticAt ℝ exp z:=analyticAt_cexp.restrictScalars
  have ah:AnalyticAt ℝ h z:=(au.comp ae).congr equal.symm
  have graph:(euclideanGraph u ∘ exp)=ᶠ[𝓝 z] logarithmicGraph h:=by
    filter_upwards [equal] with w hw
    change ![(exp w).re,(exp w).im,u (exp w)]=![(exp w).re,(exp w).im,h w]
    rw [hw];rfl
  have zero:=minimal_surface_reparametrization (euclideanGraph_contDiffAt au.contDiffAt) ae.contDiffAt ((euclideanGraph_zero_mean_curvature_iff au.contDiffAt).mpr minimal)
  exact ⟨ah,the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point ah.contDiffAt ((coordinateMeanCurvature_congr graph).symm.trans zero)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_unit_logarithmic_projection_has_a_continuous_local_two_sided_inverse_in_a_whole_neighborhood
#print axioms TwoAxisHelicoid.Paper.the_cartesian_slope_of_an_actual_log_height_equals_the_gradient_of_each_local_cartesian_height_through_the_exponential
#print axioms TwoAxisHelicoid.Paper.the_true_logarithmic_minimal_graph_equation_and_analytic_regularity_hold_for_each_exponential_pullback_of_a_classical_analytic_cartesian_minimal_sheet
