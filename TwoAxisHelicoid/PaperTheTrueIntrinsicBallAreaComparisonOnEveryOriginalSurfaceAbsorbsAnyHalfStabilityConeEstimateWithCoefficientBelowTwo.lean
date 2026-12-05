import TwoAxisHelicoid.PaperEveryIntrinsicBallOnAGenuineNonpositivelyCurvedSurfaceHasItsTrueAreaBoundedByTheSquaredDistanceWeightedGaussianCurvature
import TwoAxisHelicoid.PaperAllFarIntrinsicBallsOfUpToTheDistanceFromTheGenusCoreLieInsideSingleTrueMaterialPlanarPatches
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On every genuine original surface the full, possibly nonsimply connected,
intrinsic ball satisfies the sharp squared-cone curvature inequality. -/
theorem the_true_original_intrinsic_ball_area_is_controlled_by_its_normalized_distance_cone_curvature_mass
    (s:PaperSurface)(o:s.carrier){R:ℝ}(rp:0<R):
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    let B:={q|riemannianEDistOf g o q<ENNReal.ofReal R}
    2*μ.real B≤2*Real.pi*R^2+R^2*(∫q in B,(-surfaceGaussianCurvature g q)*(1-(riemannianEDistOf g o q).toReal/R)^2 ∂μ):=by
  intro g μ B
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  have cmp(t:ℝ):IsCompact {q|riemannianEDistOf g o q≤ENNReal.ofReal t}:=by
    by_cases ht:0≤t
    · exact all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s o ht
    · have c:=all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s o (le_refl (0:ℝ))
      simpa only [ENNReal.ofReal_of_nonpos (le_of_not_ge ht),ENNReal.ofReal_zero] using c
  have npc:=minimal_nonpos_curv_sectional g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal
  have nonpos:=minimal_nonpos_curv_gaussian g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal
  have comp:=twice_the_true_intrinsic_ball_area_is_bounded_by_two_pi_radius_squared_and_the_weighted_gaussian_curvature_on_that_same_ball g o rp cmp npc nonpos
  apply comp.trans_eq
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  field_simp [rp.ne']

/-- A uniform coefficient smaller than two in a physical bound for the
normalized distance cone on the very same balls yields genuine quadratic
times logarithmic intrinsic area growth. -/
theorem an_eventual_true_distance_cone_estimate_with_coefficient_strictly_below_two_bounds_original_intrinsic_area_by_quadratic_times_logarithm
    (s:PaperSurface)(o:s.carrier){α C:ℝ}(alpha:α<2)(nonneg:0≤C)
    (mass:∀ᶠ R:ℝ in atTop,
      let g:=s.physicalInducedMetric
      let μ:=s.physicalRiemannianArea
      let B:={q|riemannianEDistOf g o q<ENNReal.ofReal R}
      (∫q in B,(-surfaceGaussianCurvature g q)*(1-(riemannianEDistOf g o q).toReal/R)^2 ∂μ)≤
        α*μ.real B/R^2+C*(1+Real.log R)):
    ∃L>0,∀ᶠ R:ℝ in atTop,
      s.physicalRiemannianArea.real {q|riemannianEDistOf s.physicalInducedMetric o q<ENNReal.ofReal R}≤
        L*R^2*(1+Real.log R):=by
  let L:=(2*Real.pi+C)/(2-α)
  have hp:0<2-α:=sub_pos.mpr alpha
  have lp:0<L:=div_pos (by linarith only [Real.pi_pos,nonneg]) hp
  refine ⟨L,lp,?_⟩
  filter_upwards [mass,eventually_ge_atTop (1:ℝ)] with R hm large
  let g:=s.physicalInducedMetric
  let μ:=s.physicalRiemannianArea
  let B:={q|riemannianEDistOf g o q<ENNReal.ofReal R}
  let A:=μ.real B
  let M:=∫q in B,(-surfaceGaussianCurvature g q)*(1-(riemannianEDistOf g o q).toReal/R)^2 ∂μ
  have rp:0<R:=by linarith
  have r2:0<R^2:=sq_pos_of_pos rp
  have logPos:=Real.log_nonneg large
  change M≤α*A/R^2+C*(1+Real.log R) at hm
  have compare:2*A≤2*Real.pi*R^2+R^2*M:=the_true_original_intrinsic_ball_area_is_controlled_by_its_normalized_distance_cone_curvature_mass s o rp
  have m:=mul_le_mul_of_nonneg_left hm r2.le
  rw [mul_add,show R^2*(α*A/R^2)=α*A by field_simp] at m
  have extra:0≤2*Real.pi*R^2*Real.log R:=by positivity
  have res: (2-α)*A≤(2*Real.pi+C)*R^2*(1+Real.log R):=by nlinarith only [m,compare,extra]
  change A≤L*R^2*(1+Real.log R)
  unfold L
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [res]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_original_intrinsic_ball_area_is_controlled_by_its_normalized_distance_cone_curvature_mass
#print axioms TwoAxisHelicoid.Paper.an_eventual_true_distance_cone_estimate_with_coefficient_strictly_below_two_bounds_original_intrinsic_area_by_quadratic_times_logarithm

