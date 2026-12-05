import TwoAxisHelicoid.PaperRecenteredEndLimit
import TwoAxisHelicoid.PaperAnyContinuousLiftToTheSameTruePrimaryLeafOfARealAnalyticTransverseProjectionParametrizationIsItselfAnalyticMinimalAndDifferentiatesIntoTheActualTangentPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- Translation does not change either fundamental form in physical coordinates. -/
theorem physical_coordinate_mean_curvature_is_invariant_under_every_constant_spatial_translation
    (Z:ℂ→Fin 3→ℝ)(d:Fin 3→ℝ)(z:ℂ):
    coordinateMeanCurvature (fun t=>Z t+d) z=coordinateMeanCurvature Z z:=by
  have second:iteratedFDeriv ℝ 2 (fun t=>Z t+d) z=iteratedFDeriv ℝ 2 Z z:=by
    ext m
    simp only [iteratedFDeriv_succ_apply_right (n:=1),fderiv_add_const]
  simp only [coordinateMeanCurvature,second,fderiv_add_const]

namespace RecenteredEndLimit
/-- A physical graph lift can be given in translated coordinates on the actual
raw leaf. Its projection germ may have an arbitrary analytic offset. -/
theorem a_true_continuous_leaf_lift_in_arbitrarily_recentered_end_coordinates_of_an_analytic_projected_germ_is_analytic_minimal_and_every_derivative_lies_in_the_actual_translated_tangent_plane
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n x:E3}
    (flat:D.flatPlane n 0)(xr:x∈D.L\D.P)(nf:¬D.flatPlane n (inner ℝ x n))
    (P:E3→L[ℝ]ℂ)(Y:ℂ→E3)(member:∀t,Y t∈D.leaf x){z:ℂ}(cy:ContinuousAt Y z)
    (b:ℂ→ℂ)(ab:AnalyticAt ℝ b z)(proj:∀ᶠ t in 𝓝 z,P (Y t)=b t)
    (kernel:∀v∈D.tangentPlane (Y z),P (coordinateToEuclidean v)=0→v=0):
    AnalyticAt ℝ Y z ∧ coordinateMeanCurvature (surfaceCartesianEquiv ∘ Y) z=0 ∧
      ∀v:ℂ,surfaceCartesianEquiv (fderiv ℝ Y z v)∈D.tangentPlane (Y z):=by
  let A:=D.raw.atlas
  let x₀:=x+D.center
  have reg:x₀∈D.raw.L\D.raw.P:=xr
  let _:=A.intrinsicLeafTopology reg
  let M:=IntrinsicBlowdownLeaf A x₀
  let S:ℂ→M:=fun t=>⟨Y t+D.center,member t⟩
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.raw.finer D.raw.shrinks A D.raw.singular D.raw.regular D.raw.hits D.raw.outside N nc nu no (D.original_central_plane_parallel_to_a_recentered_flat_face flat) reg (D.nonflat_height nf)
  have emb:=A.single_leaf_position_isEmbedding D.raw.finer reg (fun q hq=>D.raw.regular q hq.2) D.raw.hits N nc nu no single
  have cs:ContinuousAt S z:=emb.isInducing.continuousAt_iff.mpr (cy.add continuousAt_const)
  have pr:∀ᶠ t in 𝓝 z,P (S t).position=b t+P D.center:=by
    filter_upwards [proj] with t eq
    exact (map_add P _ _).trans (congrArg (fun u:ℂ=>u+P D.center) eq)
  obtain ⟨ay,mean,tan⟩:=A.a_continuous_primary_leaf_lift_of_an_analytic_projected_germ_is_an_actual_analytic_minimal_parametrization_with_all_derivatives_in_its_true_tangent_plane reg P S cs _ (ab.add analyticAt_const) pr kernel
  have eq:(fun t=> (S t).position-D.center)=Y:=funext fun _=>add_sub_cancel_right _ _
  have translate:(surfaceCartesianEquiv ∘ (fun t=>(S t).position))=(fun t=>(surfaceCartesianEquiv ∘ Y) t+surfaceCartesianEquiv D.center):=funext fun _=>map_add surfaceCartesianEquiv _ _
  refine ⟨eq ▸ ay.sub (analyticAt_const (v:=D.center)),?_,?_⟩
  · rw [translate,physical_coordinate_mean_curvature_is_invariant_under_every_constant_spatial_translation] at mean
    exact mean
  · intro v
    simpa only [S,fderiv_add_const] using tan v
end RecenteredEndLimit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_coordinate_mean_curvature_is_invariant_under_every_constant_spatial_translation
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.a_true_continuous_leaf_lift_in_arbitrarily_recentered_end_coordinates_of_an_analytic_projected_germ_is_analytic_minimal_and_every_derivative_lies_in_the_actual_translated_tangent_plane
