import TwoAxisHelicoid.PaperEveryOriginalIntrinsicBallWhoseCenterIsSufficientlyFarInAmbientUnitsHasUniformAtMostTwiceEuclideanAreaUnderQuadraticCurvatureDecay
import TwoAxisHelicoid.PaperQuadraticCurvatureDecayBoundsEveryMovingIntrinsicBallByItsSquaredRadiusTimesTheLogarithmOfItsOuterAmbientRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure

/-- Quadratic curvature decay bounds *every* true intrinsic ball of the
original surface by the same quadratic logarithm at all large radii.
The center can move arbitrarily far in the intrinsic and ambient metrics. -/
theorem quadratic_curvature_decay_bounds_true_intrinsic_area_by_the_same_quadratic_logarithm_uniformly_over_all_centers
    (s:PaperSurface){C r:ℝ}
    (decay:∀q:s.carrier,r≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C):
    ∃L>0,∀ᶠ R:ℝ in atTop,∀y:s.carrier,s.physicalRiemannianArea.real
      {q|riemannianEDistOf s.physicalInducedMetric y q<ENNReal.ofReal R}≤L*R^2*(1+Real.log R):=by
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨o⟩:Nonempty s.carrier:=inferInstance
  obtain ⟨D,dp,far⟩:=every_ambiently_remote_original_intrinsic_ball_under_quadratic_decay_has_at_most_twice_the_euclidean_disk_area s o decay
  obtain ⟨A,ap,area⟩:=the_areas_of_all_moving_original_intrinsic_balls_are_bounded_by_their_squared_radii_times_the_logarithm_of_their_outer_ambient_radii s o decay
  let L:=max (2*Real.pi) (A*(1+Real.log (1+D)))
  have lp:0<L:=(by positivity:0<2*Real.pi).trans_le (le_max_left _ _)
  refine ⟨L,lp,?_⟩
  filter_upwards [area,eventually_ge_atTop (1:ℝ)] with R big r1
  intro y
  let d:=dist (coordinateToEuclidean (s.position y)) (coordinateToEuclidean (s.position o))
  have rp:0<R:=by linarith
  have lg:0≤Real.log R:=Real.log_nonneg r1
  by_cases remote:D*R≤d
  · apply (far _ rp y remote).trans
    calc
      2*Real.pi*R^2≤L*R^2:=mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg R)
      _≤_:=le_mul_of_one_le_right (mul_nonneg lp.le (sq_nonneg R)) (by linarith)
  · have near:R+d≤(1+D)*R:=by linarith only [lt_of_not_ge remote]
    have lt:Real.log (R+d)≤Real.log ((1+D)*R):=Real.log_le_log (add_pos_of_pos_of_nonneg rp dist_nonneg) near
    have pd:0<1+D:=by linarith
    rw [Real.log_mul pd.ne' rp.ne'] at lt
    have extra:0≤Real.log (1+D):=Real.log_nonneg (by linarith)
    have g:1+Real.log (R+d)≤(1+Real.log (1+D))*(1+Real.log R):=by nlinarith only [lt,mul_nonneg extra lg]
    apply (big y).trans
    change A*R^2*(1+Real.log (R+d))≤_
    calc
      _≤A*R^2*((1+Real.log (1+D))*(1+Real.log R)):=mul_le_mul_of_nonneg_left g (mul_nonneg ap.le (sq_nonneg R))
      _=(A*(1+Real.log (1+D)))*R^2*(1+Real.log R):=by ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R)) (by linarith)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_bounds_true_intrinsic_area_by_the_same_quadratic_logarithm_uniformly_over_all_centers
