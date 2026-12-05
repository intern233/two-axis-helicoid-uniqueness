import TwoAxisHelicoid.PaperAFirstBadRadiusOfAnyLocalizedMaterialPropertyCanBeChosenWithAllSmallerNeighboringRadiiGoodThroughoutAPrescribedMultipleOfItsIntrinsicScale
import TwoAxisHelicoid.PaperFailureOfWeakChordArcAtOneUniversalFractionOfAPhysicalRadiusForcesActualOriginalCurvatureGreaterThanTwoOverThatRadiusInsideItsDoubleIntrinsicBall
import TwoAxisHelicoid.PaperAllFarIntrinsicBallsOfUpToTheDistanceFromTheGenusCoreLieInsideSingleTrueMaterialPlanarPatches
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
/-- Uniformly on the original material metric, a bad weak chord-arc radius
has a smaller bad radius surrounded by good half-scales. The genuine point
of curvature larger than twice the reciprocal radius stays within twice
the selected radius, with all distances in physical units. -/
theorem every_actual_bad_weak_chord_arc_ball_has_a_nearby_bad_ball_with_every_neighboring_half_scale_good_and_a_short_path_to_large_curvature_at_its_own_scale:
    ∃δ>0,δ<1/2 ∧ ∀(s:PaperSurface){a R C:ℝ},0<a→0<R→0≤C→∀p:s.carrier,¬OriginalWeakChordArcAt s a δ p R→
      let d:=fun x y:s.carrier=>a*(riemannianEDistOf s.physicalInducedMetric x y).toReal
      ∃y:s.carrier,∃r>0,r≤R ∧ ¬OriginalWeakChordArcAt s a δ y r ∧ d y p+2*C*r≤2*C*R ∧
        (∀x:s.carrier,d x y≤C*r→∀u>0,u≤r/2→OriginalWeakChordArcAt s a δ x u) ∧
        ∃v:s.carrier,HasShortPhysicalPath (fun z=>a • coordinateToEuclidean (s.position z)) y v (2*r) ∧
          d y v≤2*r ∧ 2/r<surfaceCurvatureScale (fun z=>a • s.position z) v := by
  classical
  obtain ⟨δ,dp,ds,high⟩:=failure_of_weak_chord_arc_at_a_universal_fraction_of_a_material_radius_forces_curvature_above_two_over_that_radius_on_a_short_physical_path
  refine ⟨δ,dp,ds,?_⟩
  intro s a R C ap rp cp p fail d
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x y:s.carrier):riemannianEDistOf g x y=ENNReal.ofReal (dist x y):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have scaled(x y:s.carrier):d x y=a*dist x y:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  let κ:=surfaceCurvatureScale (fun q=>a • s.position q)
  have eqκ(q:s.carrier):κ q=surfaceCurvatureScale s.position q/a:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 q
  have cont:Continuous κ:=by rw [funext eqκ];exact (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const a
  let R₀:=R/a
  have r₀p:0<R₀:=div_pos rp ap
  have aR:a*R₀=R:=mul_div_cancel₀ R ap.ne'
  let L:=2*C*R₀+2
  have lp:0≤L:=by dsimp only [L];positivity
  obtain ⟨B,cap⟩:=(all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s p lp).bddAbove_image cont.continuousOn
  let B₀:=max B 0+1
  have b₀p:0<B₀:=by dsimp only [B₀];linarith only [le_max_right B 0]
  have b₀b:B≤B₀:=by dsimp only [B₀];linarith only [le_max_left B 0]
  let bad:=fun (q:s.carrier)(u:ℝ)=>¬OriginalWeakChordArcAt s a δ q (a*u)
  have lower:∃e>0,∀y:s.carrier,dist y p≤2*C*R₀→∀t>0,bad y t→e≤t:=by
    refine ⟨min 1 (1/(a*B₀)),lt_min zero_lt_one (one_div_pos.mpr (mul_pos ap b₀p)),?_⟩
    intro y near t tp no
    by_contra! tiny
    have t1:t<1:=tiny.trans_le (min_le_left _ _)
    have small:t*(a*B₀)<1:=(lt_div_iff₀ (mul_pos ap b₀p)).mp (tiny.trans_le (min_le_right _ _))
    obtain ⟨v,path,large⟩:=high s ap (mul_pos ap tp) y no
    have bound:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s ap path
    rw [ed] at bound
    have av:0≤2*(a*t)/a:=by positivity
    have distV:dist y v≤2*t:=by
      have h:dist y v≤2*(a*t)/a:=(ENNReal.ofReal_le_ofReal_iff av).mp bound
      convert h using 1;field_simp
    have inside:riemannianEDistOf g p v≤ENNReal.ofReal L:=by
      rw [ed];apply ENNReal.ofReal_le_ofReal
      rw [dist_comm y p] at near
      dsimp only [L]
      linarith only [dist_triangle p y v,near,distV,t1]
    have vcap:κ v≤B₀:=(cap (mem_image_of_mem κ inside)).trans b₀b
    have strong:2<κ v*(a*t):=(div_lt_iff₀ (mul_pos ap tp)).mp large
    nlinarith only [strong,small,mul_le_mul_of_nonneg_right vcap (mul_pos ap tp).le]
  obtain ⟨y,r,rr,rR,failed,room,good⟩:=a_bad_material_radius_with_a_local_positive_lower_scale_has_a_nearby_bad_radius_whose_half_scales_are_good_throughout_a_prescribed_neighborhood bad p r₀p cp (by change ¬OriginalWeakChordArcAt s a δ p (a*R₀);rwa [aR]) lower
  have positive:0<a*r:=mul_pos ap rr
  obtain ⟨v,path,large⟩:=high s ap positive y failed
  refine ⟨y,a*r,positive,(mul_le_mul_of_nonneg_left rR ap.le).trans_eq aR,failed,?_,?_,v,path,?_,large⟩
  · rw [scaled,←aR]
    nlinarith only [mul_le_mul_of_nonneg_left room ap.le]
  · intro x xn u up us
    have near:dist x y≤C*r:=by
      rw [scaled] at xn
      apply (mul_le_mul_iff_right₀ ap).mp
      convert xn using 1;ring
    have half:u/a≤r/2:=by apply (div_le_iff₀ ap).mpr;linarith only [us,show r/2*a=(a*r)/2 by ring]
    have h:=not_not.mp (good x near (u/a) (div_pos up ap) half)
    simpa only [mul_div_cancel₀ u ap.ne'] using h
  · have bound:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s ap path
    rw [ed] at bound
    rw [scaled,mul_comm a,←le_div_iff₀ ap]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_bad_weak_chord_arc_ball_has_a_nearby_bad_ball_with_every_neighboring_half_scale_good_and_a_short_path_to_large_curvature_at_its_own_scale
