import TwoAxisHelicoid.PaperOneIntrinsicBallInTheOriginalPhysicalExteriorObeysAUniformAreaBoundUsingItsActualOuterAmbientRadius
set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- If the curvature scale throughout a true geometric ball is at most its
inverse radius, the cut-time area comparison gives an absolute area bound. -/
theorem the_area_of_a_true_original_intrinsic_ball_with_inverse_radius_curvature_bound_is_at_most_twice_euclidean
    (s:PaperSurface)(y:s.carrier){R:ℝ}(rp:0<R):
    let g:=s.physicalInducedMetric
    let μ:=s.physicalRiemannianArea
    let B:={q|riemannianEDistOf g y q<ENNReal.ofReal R}
    (∀q∈B,surfaceCurvatureScale s.position q≤1/R)→μ.real B≤2*Real.pi*R^2:=by
  intro g μ B curve
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  let _ :MeasurableSpace s.carrier:=borel s.carrier
  let _ :BorelSpace s.carrier:=⟨rfl⟩
  let _ :IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) g
  let V:=fun q=> -surfaceGaussianCurvature g q
  let d:=fun q=>(riemannianEDistOf g y q).toReal
  let c:=fun q=>1-d q/R
  let K:={q|riemannianEDistOf g y q≤ENNReal.ofReal R}
  have compact:IsCompact K:=all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s y rp.le
  have sub:B⊆K:=fun q h=>(show riemannianEDistOf g y q<ENNReal.ofReal R from h).le
  have cd:Continuous d:=continuous_iff_continuousAt.mpr fun q=>(ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g y q)).comp (disk_cut_free_dist_continuous g y).continuousAt
  have cv:Continuous V:=(surfaceGaussianCurvature_continuous g).neg
  have cc:Continuous c:=continuous_const.sub (cd.div_const _)
  have mB:MeasurableSet B:=(isOpen_lt (disk_cut_free_dist_continuous g y) continuous_const).measurableSet
  have right:IntegrableOn (fun _:s.carrier=>(1/R)^2) B μ:=(continuous_const.continuousOn.integrableOn_compact (μ:=μ) compact).mono_set sub
  have left:IntegrableOn (fun q=>V q*(c q)^2) B μ:=((cv.mul (cc.pow 2)).continuousOn.integrableOn_compact (μ:=μ) compact).mono_set sub
  have bound(q:s.carrier)(hq:q∈B):V q*(c q)^2≤(1/R)^2:=by
    have h:riemannianEDistOf g y q<ENNReal.ofReal R:=hq
    have short:d q<R:=by
      have eq:=ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g y q)
      rw [←eq] at h
      exact (ENNReal.ofReal_lt_ofReal_iff rp).mp h
    have nonneg:0≤c q:=sub_nonneg.mpr ((div_le_one rp).mpr short.le)
    have one:c q≤1:=sub_le_self _ (div_nonneg ENNReal.toReal_nonneg rp.le)
    have sq:(c q)^2≤1:=(pow_le_pow_left₀ nonneg one 2).trans_eq (one_pow _)
    have ident:(surfaceCurvatureScale s.position q)^2=V q:=minimal_nonpos_curv_scale_sq g s.smooth (fun _ _ _=>rfl) s.regular_charts s.minimal q
    calc
      _ ≤ V q*1:=mul_le_mul_of_nonneg_left sq (ident ▸ sq_nonneg _)
      _ ≤ _:=by rw [mul_one,←ident];exact pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) (curve q hq) 2
  have mass:=setIntegral_mono_on left right mB bound
  rw [setIntegral_const,smul_eq_mul] at mass
  have compare:=the_true_original_intrinsic_ball_area_is_controlled_by_its_normalized_distance_cone_curvature_mass s y rp
  change 2*μ.real B≤2*Real.pi*R^2+R^2*(∫q in B,V q*(c q)^2 ∂μ) at compare
  have mult:=mul_le_mul_of_nonneg_left mass (sq_nonneg R)
  rw [show R^2*(μ.real B*(1/R)^2)=μ.real B by field_simp] at mult
  linarith only [compare,mult]

/-- The quadratic curvature hypothesis implies the absolute area bound for
all radii whose metric balls are small compared with their centers' ambient
distances from one fixed original point. -/
theorem every_ambiently_remote_original_intrinsic_ball_under_quadratic_decay_has_at_most_twice_the_euclidean_disk_area
    (s:PaperSurface)(o:s.carrier){C r:ℝ}
    (decay:∀q:s.carrier,r≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C):
    let X:=coordinateToEuclidean ∘ s.position
    ∃D≥1,∀R:ℝ,0<R→∀y:s.carrier,D*R≤dist (X y) (X o)→
      s.physicalRiemannianArea.real {q|riemannianEDistOf s.physicalInducedMetric y q<ENNReal.ofReal R}≤2*Real.pi*R^2:=by
  intro X
  obtain ⟨H,h1,bd⟩:=original_quadratic_curvature_decay_gives_a_whole_regularized_curvature_bound_about_each_material_center s o decay
  refine ⟨2*H+1,by linarith,?_⟩
  intro R rp y remote
  apply the_area_of_a_true_original_intrinsic_ball_with_inverse_radius_curvature_bound_is_at_most_twice_euclidean s y rp
  intro q hq
  have near:dist (X y) (X q)≤R:=ambient_distance_le_marked_intrinsic_radius s.physicalInducedMetric s.smooth (fun _ _ _=>rfl) rp.le (show riemannianEDistOf s.physicalInducedMetric y q<ENNReal.ofReal R from hq).le
  have distance:2*H*R≤dist (X q) (X o)+1:=by linarith only [dist_triangle (X y) (X q) (X o),remote,near]
  have mult:=mul_le_mul_of_nonneg_right distance (surfaceCurvatureScale_nonnegative s.position q)
  have prod:(2*H)*(R*surfaceCurvatureScale s.position q)≤(2*H)*1:=by linarith only [mult,bd q]
  have cancel:=le_of_mul_le_mul_left prod (by linarith:0<2*H)
  exact (le_div_iff₀ rp).mpr (by linarith only [cancel,mul_comm R (surfaceCurvatureScale s.position q)])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_area_of_a_true_original_intrinsic_ball_with_inverse_radius_curvature_bound_is_at_most_twice_euclidean
#print axioms TwoAxisHelicoid.Paper.every_ambiently_remote_original_intrinsic_ball_under_quadratic_decay_has_at_most_twice_the_euclidean_disk_area
