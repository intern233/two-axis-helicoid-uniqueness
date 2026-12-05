import TwoAxisHelicoid.PaperQuadraticCurvatureDecayBoundsTheAreasOfAllTrueIntrinsicBallsUniformlyOverEveryMaterialCenter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure

/-- One constant bounds every intrinsic ball on the original surface at
every positive radius, including all balls with moving centers and all
small scales. The logarithmic correction is zero below unit radius. -/
theorem quadratic_curvature_decay_bounds_all_true_ball_areas_at_all_positive_radii_and_all_centers
    (s:PaperSurface){C r:ℝ}
    (decay:∀q:s.carrier,r≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C):
    ∃L>0,∀R:ℝ,0<R→∀y:s.carrier,s.physicalRiemannianArea.real
      {q|riemannianEDistOf s.physicalInducedMetric y q<ENNReal.ofReal R}≤L*R^2*(1+max 0 (Real.log R)):=by
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ := s.physical_sigmaCompactSpace
  let _ : MeasurableSpace s.carrier := borel s.carrier
  let _ : BorelSpace s.carrier := ⟨rfl⟩
  let _ : IsFiniteMeasureOnCompacts s.physicalRiemannianArea := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  obtain ⟨o⟩:Nonempty s.carrier:=inferInstance
  obtain ⟨H,h1,hbound⟩:=original_quadratic_curvature_decay_gives_a_whole_regularized_curvature_bound_about_each_material_center s o decay
  have curv(q:s.carrier):surfaceCurvatureScale s.position q≤2*H:=by
    have n:=surfaceCurvatureScale_nonnegative s.position q
    apply le_trans _ (hbound q)
    exact le_mul_of_one_le_left n (le_add_of_nonneg_left dist_nonneg)
  obtain ⟨A,ap,est⟩:=quadratic_curvature_decay_bounds_true_intrinsic_area_by_the_same_quadratic_logarithm_uniformly_over_all_centers s decay
  obtain ⟨F,upper⟩:=eventually_atTop.1 est
  let D:=max 1 F
  have dp:0<D:=zero_lt_one.trans_le (le_max_left _ _)
  have fd:F≤D:=le_max_right _ _
  let P:=A*D^2*(1+Real.log D)
  have pn:0≤P:=mul_nonneg (mul_nonneg ap.le (sq_nonneg D)) (by linarith only [Real.log_nonneg (show 1≤D from le_max_left _ _)])
  let L:=max (2*Real.pi) (max A (P*(2*H)^2))
  have lp:0<L:=(by positivity:0<2*Real.pi).trans_le (le_max_left _ _)
  have aL:A≤L:=(le_max_left _ _).trans (le_max_right _ _)
  have pL:P*(2*H)^2≤L:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,lp,?_⟩
  intro R rp y
  let B(t:ℝ):={q|riemannianEDistOf s.physicalInducedMetric y q<ENNReal.ofReal t}
  have extra:1≤1+max 0 (Real.log R):=le_add_of_nonneg_right (le_max_left _ _)
  have grow:L*R^2≤L*R^2*(1+max 0 (Real.log R)):=le_mul_of_one_le_right (mul_nonneg lp.le (sq_nonneg R)) extra
  by_cases big:D≤R
  · apply (upper R (fd.trans big) y).trans
    rw [max_eq_right (Real.log_nonneg ((le_max_left 1 F).trans big))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aL (sq_nonneg R)) (by linarith only [Real.log_nonneg ((le_max_left 1 F).trans big)])
  · by_cases small:(2*H)*R≤1
    · apply le_trans _ grow
      apply (the_area_of_a_true_original_intrinsic_ball_with_inverse_radius_curvature_bound_is_at_most_twice_euclidean s y rp
        (fun q _=>(curv q).trans ((le_div_iff₀ rp).mpr small))).trans
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg R)
    · have sub:B R⊆B D:=fun q h=>(show riemannianEDistOf s.physicalInducedMetric y q<ENNReal.ofReal R from h).trans_le (ENNReal.ofReal_le_ofReal (lt_of_not_ge big).le)
      have sub':B D⊆{q|riemannianEDistOf s.physicalInducedMetric y q≤ENNReal.ofReal D}:=fun q h=>(show riemannianEDistOf s.physicalInducedMetric y q<ENNReal.ofReal D from h).le
      have finite:s.physicalRiemannianArea (B D)≠⊤:=((measure_mono sub').trans_lt (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s y dp.le).measure_lt_top).ne
      have one:(1:ℝ)≤((2*H)*R)^2:=by nlinarith only [sq_nonneg ((2*H)*R-1),lt_of_not_ge small]
      calc
        _ ≤ s.physicalRiemannianArea.real (B D):=measureReal_mono sub finite
        _ ≤ P:=upper D fd y
        _ ≤ P*((2*H)*R)^2:=le_mul_of_one_le_right pn one
        _ = (P*(2*H)^2)*R^2:=by ring
        _ ≤ L*R^2:=mul_le_mul_of_nonneg_right pL (sq_nonneg R)
        _ ≤ _:=grow
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_bounds_all_true_ball_areas_at_all_positive_radii_and_all_centers
