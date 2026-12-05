import TwoAxisHelicoid.PaperEveryShortMaterialPathLiftsToTheGlobalGeodesicPlaneWithEndpointDisplacementAtMostItsActualPhysicalSpeed
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.AddTorsor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

/-- Straight parameter segments give material paths on any convex chart with a known upper
physical chord bound. -/
theorem a_convex_physical_material_chart_bounds_short_material_paths_between_all_parameter_points
    {M:Type*}[TopologicalSpace M](X:M→E3)(φ:ℂ→M){D:Set ℂ}(conv:Convex ℝ D)
    (cf:ContinuousOn φ D){B:ℝ}(nn:0≤B)
    (up:∀u∈D,∀v∈D,dist (X (φ u)) (X (φ v))≤B*dist u v):
    ∀u∈D,∀v∈D,HasShortPhysicalPath X (φ u) (φ v) (B*dist u v):=by
  intro u iu v iv
  let line:=Path.segment u v
  have into(t:unitInterval):line t∈D:=conv.lineMap_mem iu iv t.property
  let γ:Path (φ u) (φ v):=⟨⟨φ ∘ line,cf.comp_continuous line.continuous into⟩,congrArg φ line.source,congrArg φ line.target⟩
  refine ⟨γ,⟨B*dist u v,mul_nonneg nn dist_nonneg⟩,le_rfl,LipschitzWith.of_dist_le_mul ?_⟩
  intro t w
  have len:dist (line t) (line w)≤dist u v*dist t w:=(lipschitzWith_lineMap (𝕜:=ℝ) u v).dist_le_mul t w
  exact (up _ (into t) _ (into w)).trans ((mul_le_mul_of_nonneg_left len nn).trans_eq (mul_assoc _ _ _).symm)

/-- An actual material chart with a uniform speed bound on a disk lifts through the true
normal exponential at a prescribed parameter point, preserving that upper Lipschitz bound in
curvature units. The lifted domain can be compared directly across different original scales. -/
theorem each_bounded_speed_original_material_disk_has_a_centered_normal_parameter_lift_with_the_same_rescaled_speed_bound
    (s:PaperSurface)(p:s.carrier)(b:ℝ)(bp:0<b)(u:ℂ)(φ:ℂ→s.carrier){r B:ℝ}(rp:0<r)(nn:0≤B)
    (cf:ContinuousOn φ (closedBall 0 r))
    (start:φ 0=framedExpMap s.physicalInducedMetric p (b⁻¹ • u))
    (normal:IsNormalIntrinsicBall s.physicalInducedMetric p ((‖u‖+3*B*r+1)/b))
    (up:∀x∈closedBall (0:ℂ) r,∀y∈closedBall (0:ℂ) r,
      dist (b • coordinateToEuclidean (s.position (φ x))) (b • coordinateToEuclidean (s.position (φ y)))≤B*dist x y):
    ∃G:ℂ→ℂ,G 0=u ∧
      (∀x∈closedBall (0:ℂ) r,framedExpMap s.physicalInducedMetric p (b⁻¹ • G x)=φ x) ∧
      ∀x∈closedBall (0:ℂ) r,∀y∈closedBall (0:ℂ) r,dist (G x) (G y)≤B*dist x y:=by
  classical
  let X:=coordinateToEuclidean ∘ s.position
  let W:=fun q:s.carrier=>b • X q
  let D:=closedBall (0:ℂ) r
  let R:=‖u‖+3*B*r+1
  have iz:(0:ℂ)∈D:=mem_closedBall_self rp.le
  have sc(k l:s.carrier):dist (X k) (X l)=b⁻¹*dist (W k) (W l):=by
    simp only [W,dist_smul₀,Real.norm_of_nonneg bp.le,←mul_assoc,inv_mul_cancel₀ bp.ne',one_mul]
  have path(x:ℂ)(ix:x∈D)(y:ℂ)(iy:y∈D):HasShortPhysicalPath X (φ x) (φ y) ((B*dist x y)/b):=by
    have h:=a_convex_physical_material_chart_bounds_short_material_paths_between_all_parameter_points W φ (convex_closedBall (0:ℂ) r) cf nn up x ix y iy
    simpa only [div_eq_inv_mul] using h.of_dist_scale (inv_pos.mpr bp) sc
  have pick(x:ℂ)(ix:x∈D):∃w:ℂ,framedExpMap s.physicalInducedMetric p w=φ x ∧ dist w (b⁻¹ • u)≤(B*‖x‖)/b:=by
    have h:=path 0 iz x ix
    rw [start,dist_zero_left] at h
    exact every_short_physical_material_path_has_a_geodesic_plane_lift_with_endpoint_displacement_bounded_by_its_actual_speed s p _ _ h
  let f:=fun x:ℂ=>if ix:x∈D then (pick x ix).choose else b⁻¹ • u
  have get(x:ℂ)(ix:x∈D):framedExpMap s.physicalInducedMetric p (f x)=φ x ∧ dist (f x) (b⁻¹ • u)≤(B*‖x‖)/b:=by
    simpa only [f,dite_eq_left ix] using (pick x ix).choose_spec
  have fs:f 0=b⁻¹ • u:=dist_le_zero.mp (by simpa only [norm_zero,mul_zero,zero_div] using (get 0 iz).2)
  have bound(x:ℂ)(ix:x∈D):‖f x‖≤(‖u‖+B*r)/b:=by
    have h:=dist_triangle (f x) (b⁻¹ • u) 0
    rw [dist_zero_right,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr bp.le),←div_eq_inv_mul] at h
    have nx:=mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp ix) nn
    have dist':=div_le_div_of_nonneg_right nx bp.le
    rw [add_div]
    linarith only [h,(get x ix).2,dist']
  have extra:0≤B*r:=mul_nonneg nn rp.le
  have within(x:ℂ)(ix:x∈D):f x∈ball (0:ℂ) (R/b):=by
    apply mem_ball_zero_iff.mpr ((bound x ix).trans_lt ?_)
    apply (div_lt_div_iff_of_pos_right bp).mpr
    dsimp only [R];linarith only [extra]
  let G:=fun x=>b • f x
  refine ⟨G,by simp only [G,fs,smul_smul,mul_inv_cancel₀ bp.ne',one_smul],?_,?_⟩
  · intro x ix
    simpa only [G,smul_smul,inv_mul_cancel₀ bp.ne',one_smul] using (get x ix).1
  · intro x ix y iy
    have h:=path y iy x ix
    rw [←(get y iy).1,←(get x ix).1,dist_comm y x] at h
    have dxy:dist x y≤2*r:=by
      have tri:=dist_triangle_right x y 0
      rw [dist_zero_right,dist_zero_right] at tri
      linarith only [tri,mem_closedBall_zero_iff.mp ix,mem_closedBall_zero_iff.mp iy]
    have room:‖f y‖+(B*dist x y)/b<R/b:=by
      apply (add_le_add_left (bound y iy) _).trans_lt
      rw [←add_div,div_lt_div_iff_of_pos_right bp]
      dsimp only [R]
      linarith only [mul_le_mul_of_nonneg_left dxy nn,mul_left_comm B 2 r,mul_assoc B 2 r]
    have d:=a_short_material_path_between_two_points_of_one_normal_ball_bounds_the_distance_of_their_prescribed_geodesic_parameters s p normal room (within x ix) h
    rw [le_div_iff₀ bp] at d
    simpa only [G,dist_smul₀,Real.norm_of_nonneg bp.le,mul_comm b] using d
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_convex_physical_material_chart_bounds_short_material_paths_between_all_parameter_points
#print axioms TwoAxisHelicoid.Paper.each_bounded_speed_original_material_disk_has_a_centered_normal_parameter_lift_with_the_same_rescaled_speed_bound
