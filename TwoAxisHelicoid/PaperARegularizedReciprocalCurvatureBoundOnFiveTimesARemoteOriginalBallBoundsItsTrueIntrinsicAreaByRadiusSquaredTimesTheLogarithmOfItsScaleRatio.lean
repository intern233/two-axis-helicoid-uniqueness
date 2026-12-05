import TwoAxisHelicoid.PaperEverySmoothTestInsideASingleRemoteCurvatureControlledOriginalBallHasHalfStabilityUpToTheLogarithmOfItsOuterToInnerRadiusRatio
import TwoAxisHelicoid.PaperATrueOriginalIntrinsicDistanceBallOfAnyPositiveRadiusObeysTheSharpAreaAbsorptionFromAScaleIndependentLogarithmicHalfStabilityDefect
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A local reciprocal spatial curvature bound, valid only out to five times one
remote radius and softened at any inner length, bounds the actual intrinsic ball
area with a logarithmic scale-ratio loss. All constants precede both lengths
and the choice of center. -/
theorem a_regularized_reciprocal_curvature_bound_on_five_times_one_remote_original_ball_bounds_its_true_intrinsic_area_by_its_squared_radius_times_the_logarithmic_scale_ratio
    (s:PaperSurface) :
    let X:=coordinateToEuclidean ∘ s.position
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    ∃A>0,∀{H:ℝ},1≤H→∃L>0,∀{δ t:ℝ},0<δ→16*δ≤t→∀o:s.carrier,A+3*t≤‖X o‖ →
      (∀x:s.carrier,dist (X x) (X o)≤5*t→(dist (X x) (X o)+δ)*surfaceCurvatureScale s.position x≤2*H) →
      μ {q|riemannianEDistOf g o q<ENNReal.ofReal t} ≤ ENNReal.ofReal (L*t^2*(1+Real.log (t/δ))) := by
  classical
  intro X g μ
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  obtain ⟨B,bp,cut⟩:=every_smooth_test_inside_one_remote_ball_with_regularized_reciprocal_curvature_control_has_a_logarithmic_half_stability_error s
  obtain ⟨Φ,scale,ck,sc,sp,metric⟩:=the_original_intrinsic_metric_has_one_cofinal_conformal_diffeomorphism_with_continuous_positive_scale s
  have continuousX:Continuous X:=coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous
  obtain ⟨P,pp,cap⟩:=(ck.image continuousX).isBounded.exists_pos_norm_le
  refine ⟨B+P,add_pos bp pp,?_⟩
  intro H h1
  obtain ⟨J,jp,targets⟩:=cut h1 (1/10) (by norm_num)
  let L:=4*Real.pi+2+2*J
  have lp:0<L:=by dsimp only [L];positivity
  refine ⟨L,lp,?_⟩
  intro δ t dp large o far curve
  have tp:0<t:=by linarith only [large,dp]
  let d:=fun q=>(riemannianEDistOf g o q).toReal
  let V:={q|d q<t}
  have same : {q|riemannianEDistOf g o q<ENNReal.ofReal t}=V:=by
    ext q
    change riemannianEDistOf g o q<ENNReal.ofReal t ↔ (riemannianEDistOf g o q).toReal<t
    nth_rw 1 [←ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g o q)]
    exact ENNReal.ofReal_lt_ofReal_iff tp
  have near(q:s.carrier)(hq:q∈V):dist (X q) (X o)<t:=by
    have cmp:=ambient_distance_le_marked_intrinsic_radius g s.smooth (fun _ _ _=>rfl) (p:=o) (q:=q)
      (R:=d q) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g o q)).ge
    exact (dist_comm _ _).trans_lt (cmp.trans_lt (show d q<t from hq))
  have fits : V⊆Φ.target:=by
    intro q hq
    by_contra miss
    have small:=cap (X q) (mem_image_of_mem X miss)
    have tri:=dist_triangle (X o) (X q) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (X o) (X q)] at tri
    linarith only [far,bp,tp,near q hq,small,tri]
  have tests:=targets dp large o (by linarith only [far,pp]) curve
  have upper:=a_true_original_intrinsic_ball_of_any_positive_radius_absorbs_its_logarithmic_half_stability_defect_with_uniform_constants s o tp (T:=t/δ) ((le_div_iff₀ dp).mpr (by linarith only [large,dp])) Φ sc sp metric fits
    (fun f sf cf unit supp=>tests f sf cf unit (supp.trans near))
  have compact:=all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s o tp.le
  have finite:μ V≠⊤:=ne_top_of_le_ne_top compact.measure_lt_top.ne
    (measure_mono (s:=V) (t:={q|riemannianEDistOf g o q≤ENNReal.ofReal t}) (fun q hq=>(show riemannianEDistOf g o q<ENNReal.ofReal t by change q∈{q|riemannianEDistOf g o q<ENNReal.ofReal t};rwa [same]).le))
  rw [same,←ENNReal.ofReal_toReal finite]
  exact ENNReal.ofReal_le_ofReal upper
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_regularized_reciprocal_curvature_bound_on_five_times_one_remote_original_ball_bounds_its_true_intrinsic_area_by_its_squared_radius_times_the_logarithmic_scale_ratio
