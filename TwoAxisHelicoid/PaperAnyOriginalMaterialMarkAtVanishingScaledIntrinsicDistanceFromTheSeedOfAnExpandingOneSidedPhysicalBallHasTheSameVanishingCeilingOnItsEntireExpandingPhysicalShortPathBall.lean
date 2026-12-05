import TwoAxisHelicoid.PaperARefiningRadialFamilyOfHighCurvatureOriginalSamplesProducesTwoIntrinsicallyCloseMaterialCoresWhoseIntrinsicSeparationAndBothCurvatureScaleSpatialSeparationsDivergeInTheSameConfinementWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold Bundle
open scoped Topology RealInnerProductSpace ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem a_nearby_original_mark_in_an_expanding_one_sided_physical_ball_inherits_the_same_height_ceiling_on_its_entire_half_radius_short_path_ball
    (s:PaperSurface){l:Filter ℕ}{a S K:ℕ→ℝ}(ap:∀i,0<a i)(sg:Tendsto S l atTop)(kg:Tendsto K l atTop)
    (seed p:ℕ→s.carrier)(P:ℕ→s.carrier→Prop):
    let X:=fun i (v:s.carrier)=>a i • coordinateToEuclidean (s.position v)
    let d:=fun i (v z:s.carrier)=>a i*(riemannianEDistOf s.physicalInducedMetric v z).toReal
    (∀ᶠ i in l,d i (seed i) (p i)≤(K i)⁻¹ ∧ ∀u:s.carrier,d i (seed i) u<S i→P i u)→
    ∀ᶠ i in l,∀u:s.carrier,HasShortPhysicalPath (X i) (p i) u (S i/2)→P i u := by
  intro X d law
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let g:=s.physicalInducedMetric
  let _:=intrinsicSurfaceMetric g
  have ed(x q:s.carrier):riemannianEDistOf g x q=ENNReal.ofReal (dist x q):=by rw [←intrinsicSurfaceMetric_edist,edist_dist]
  have scaled(i:ℕ)(x q:s.carrier):d i x q=a i*dist x q:=by dsimp only [d];rw [ed,ENNReal.toReal_ofReal dist_nonneg]
  filter_upwards [law,sg.eventually_gt_atTop 2,kg.eventually_ge_atTop 1] with i f big kp u path
  have near:=a_scaled_material_short_path_bounds_the_actual_original_riemannian_distance s (ap i) path
  change riemannianEDistOf g (p i) u≤ENNReal.ofReal ((S i/2)/a i) at near
  rw [ed,ENNReal.ofReal_le_ofReal_iff (div_nonneg (by linarith only [big]) (ap i).le),le_div_iff₀ (ap i)] at near
  have tri:=mul_le_mul_of_nonneg_left (dist_triangle (seed i) (p i) u) (ap i).le
  have one:(K i)⁻¹≤1:=by simpa only [inv_one] using inv_anti₀ zero_lt_one kp
  apply f.2
  have sep:=f.1
  rw [scaled] at sep ⊢
  nlinarith only [sep,one,near,tri,big]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nearby_original_mark_in_an_expanding_one_sided_physical_ball_inherits_the_same_height_ceiling_on_its_entire_half_radius_short_path_ball
