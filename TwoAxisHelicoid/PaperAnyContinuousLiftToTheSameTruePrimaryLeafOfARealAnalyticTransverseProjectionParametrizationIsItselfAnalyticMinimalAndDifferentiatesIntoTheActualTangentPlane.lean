import TwoAxisHelicoid.PaperTheTransverseProjectionOfAnActualPrimaryRegularLeafHasARealAnalyticInverseSpatialGermWhoseActualCartesianMeanCurvatureIsZero
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem BlowdownRegularAtlas.a_continuous_primary_leaf_lift_of_an_analytic_projected_germ_is_an_actual_analytic_minimal_parametrization_with_all_derivatives_in_its_true_tangent_plane
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {x:E3}(regular:x∈L\S)(P:E3→L[ℝ]ℂ):
    letI:=A.intrinsicLeafTopology regular
    ∀(Z:ℂ→IntrinsicBlowdownLeaf A x){z:ℂ},ContinuousAt Z z → ∀b:ℂ→ℂ,AnalyticAt ℝ b z →
    (∀ᶠ t in 𝓝 z,P (Z t).position=b t) →
    (∀v∈A.tangentPlane (Z z).position,P (coordinateToEuclidean v)=0 → v=0) →
      let Y:=fun t=> (Z t).position
      AnalyticAt ℝ Y z ∧ coordinateMeanCurvature (surfaceCartesianEquiv ∘ Y) z=0 ∧
      ∀v:ℂ,surfaceCartesianEquiv (fderiv ℝ Y z v)∈A.tangentPlane (Z z).position := by
  let _:=A.intrinsicLeafTopology regular
  intro Z z cz b ab proj kernel Y
  obtain ⟨g,ag,mg,tangent,_,near⟩:=A.at_every_transverse_point_of_an_actual_regular_leaf_the_projection_has_a_real_analytic_inverse_spatial_germ_with_zero_cartesian_mean_curvature regular (Z z) P kernel
  have center:P (Z z).position=b z:=proj.self_of_nhds
  rw [center] at ag mg tangent
  have eq:Y =ᶠ[𝓝 z] g ∘ b:=by
    filter_upwards [cz near,proj] with t ht hb
    exact ht.trans (congrArg g hb)
  have ay:AnalyticAt ℝ Y z:=(ag.comp ab).congr eq.symm
  have frame:(surfaceCartesianEquiv ∘ Y) =ᶠ[𝓝 z] (surfaceCartesianEquiv ∘ g) ∘ b:=eq.fun_comp surfaceCartesianEquiv
  have cm:ContDiffAt ℝ 2 (surfaceCartesianEquiv ∘ g) (b z):=(surfaceCartesianEquiv.toContinuousLinearMap.analyticAt _ |>.comp ag).contDiffAt
  refine ⟨ay,?_,?_⟩
  · rw [coordinateMeanCurvature_congr frame]
    exact minimal_surface_reparametrization cm ab.contDiffAt mg
  · intro v
    have comp:=ag.differentiableAt.hasFDerivAt.comp z ab.differentiableAt.hasFDerivAt
    rw [eq.fderiv_eq,comp.fderiv]
    exact tangent (fderiv ℝ b z v)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.a_continuous_primary_leaf_lift_of_an_analytic_projected_germ_is_an_actual_analytic_minimal_parametrization_with_all_derivatives_in_its_true_tangent_plane
