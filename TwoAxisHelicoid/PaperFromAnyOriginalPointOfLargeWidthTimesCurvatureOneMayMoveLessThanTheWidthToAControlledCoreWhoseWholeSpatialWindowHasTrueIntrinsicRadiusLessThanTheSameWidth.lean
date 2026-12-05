import TwoAxisHelicoid.PaperEveryLongIntrinsicRadialSubintervalAlongOneSpatiallyConfinedMaterialArcContainsACoreWhoseCurvatureIsArbitrarilyLargeRelativeToTheReciprocalAmbientWidth
set_option maxHeartbeats 500000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Point selection and all-sheet access with one common physical budget.
The width may vary. The intrinsic control radius and the spatial test
radius are specified independently in the resulting core's own units. -/
theorem one_short_move_from_a_remote_sample_of_large_width_times_curvature_supplies_growing_internal_control_and_captures_all_sheets_in_a_prescribed_multiple_of_its_curvature_length {T K:ℝ}(tp:0<T)(kp:0<K):
    ∃H>0,∀s:PaperSurface,∃B>0,∀{a e:ℝ},0<a→0<e→
    let X:=fun q:s.carrier=>a • coordinateToEuclidean (s.position q)
    let κ:=surfaceCurvatureScale (fun q=>a • s.position q)
    let d:=fun x q:s.carrier=>a*(riemannianEDistOf s.physicalInducedMetric x q).toReal
    ∀p:s.carrier,H<e*κ p→a*B+2*e≤‖X p‖→
      ∃q:s.carrier,(HasShortPhysicalPath X p q e ∧ κ p≤κ q ∧ ∀v:s.carrier,HasShortPhysicalPath X q v (K/κ q)→κ v≤2*κ q) ∧
        0<κ q ∧ ∀v:s.carrier,dist (X v) (X q)<T/κ q→d q v≤e := by
  obtain ⟨C,J,cp,jp,all⟩:=all_original_sheets_in_any_multiple_of_a_controlled_curvature_length_have_short_paths T tp
  let P:=K+C+1
  have pp:0<P:=by dsimp only [P];linarith
  let H:=2*P+J
  have hp:0<H:=by dsimp only [H];linarith
  refine ⟨H,hp,?_⟩
  intro s
  obtain ⟨B,bp,use⟩:=all s
  refine ⟨B,bp,?_⟩
  intro a e ap ep X κ d
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x q:s.carrier):riemannianEDistOf g x q=ENNReal.ofReal (dist x q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have sd(x q:s.carrier):d x q=a*dist x q:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  have budget{x q:s.carrier}(path:HasShortPhysicalPath X x q e):d x q≤e:=by
    have near:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s ap path
    change riemannianEDistOf g x q≤ENNReal.ofReal (e/a) at near
    rw [ed,ENNReal.ofReal_le_ofReal_iff (div_nonneg ep.le ap.le),le_div_iff₀ ap] at near
    rw [sd,mul_comm];exact near
  have proper:IsProperMap X:=(Homeomorph.smulOfNeZero a ap.ne').isProperMap.comp (surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap)
  have cur(v:s.carrier):κ v=surfaceCurvatureScale s.position v/a:=by simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal ap 0 v
  have ct:Continuous κ:=by simpa only [funext cur] using (surfaceCurvatureScale_continuous s.regular_charts s.minimal).div_const a
  intro p hi far
  have pos:0<κ p:=pos_of_mul_pos_right (hp.trans hi) ep.le
  obtain ⟨q,inc,path,control⟩:=curvature_doubling_in_arbitrary_intrinsic_physical_units X proper κ ct p pp pos
  have qp:=pos.trans_le inc
  have eq:e*κ p≤e*κ q:=mul_le_mul_of_nonneg_left inc ep.le
  have path':HasShortPhysicalPath X p q e:=path.mono ((div_le_iff₀ pos).mpr (by dsimp only [H] at hi;linarith only [hi,jp]))
  have f:a*B+J/κ q≤‖X q‖:=by
    have tri:=dist_triangle (X p) (X q) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (X p)] at tri
    have le:J/κ q≤e:=(div_le_iff₀ qp).mpr (by dsimp only [H] at hi;linarith only [hi,eq,pp])
    linarith only [tri,path'.dist_le,le,far]
  refine ⟨q,⟨path',inc,fun v hv=>control v (hv.mono ((div_le_div_iff_of_pos_right qp).mpr (by dsimp only [P];linarith)))⟩,qp,?_⟩
  intro v near
  obtain ⟨access,_⟩:=use a ap q qp f (fun v hv=>control v (hv.mono ((div_le_div_iff_of_pos_right qp).mpr (by dsimp only [P];linarith)))) v near
  apply budget (access.mono ((div_le_iff₀ qp).mpr ?_))
  dsimp only [H,P] at hi
  linarith only [hi,eq,kp,cp,jp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_short_move_from_a_remote_sample_of_large_width_times_curvature_supplies_growing_internal_control_and_captures_all_sheets_in_a_prescribed_multiple_of_its_curvature_length
