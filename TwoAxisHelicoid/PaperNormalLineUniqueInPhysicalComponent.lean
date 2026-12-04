import TwoAxisHelicoid.PaperPhysicalComponentMeetsNormalLine
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace

theorem tangent_disk_center_has_only_one_transverse_normal_hit {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y:M→Fin 3→ℝ} {N:M→E3} {p:M} {B D:ℝ} (G:UniformTangentGraph Y N p B D)
    (uN:‖N p‖=1) {n:E3} (un:‖n‖=1) {σ:ℝ} (tilt:‖n-σ • N p‖≤1/4)
    {z:ℂ} (hz:z∈ball 0 D) {t:ℝ} (line:G.complexPosition uN z-G.complexPosition uN 0=t • n):t=0:=by
  let K:=normalReferencePlane (N p)
  let π:=K.orthogonalProjectionOnto
  have zero:π (N p)=0:=by
    apply Subtype.ext
    change ((normalReferencePlane (N p)).orthogonalProjectionOnto (N p):E3)=0
    rw [normalReferencePlane_projection uN,fixedNormalProjection_apply,projectedTangentVelocity,real_inner_self_eq_norm_sq,uN,one_pow,one_smul,sub_self]
  have πn:‖π n‖≤1/4:=by
    have eq:π (n-σ • N p)=π n:=by rw [map_sub,map_smul,zero,smul_zero,sub_zero]
    exact ((eq ▸ K.norm_orthogonalProjectionOnto_apply_le (n-σ • N p)):‖π n‖≤_).trans tilt
  have proj:π (G.complexPosition uN z-G.complexPosition uN 0)=normalReferencePlaneCoordinates uN z:=by
    rw [G.complexPosition_zero]
    exact G.projection _ ((normalReferencePlaneCoordinates_ball uN).mpr hz)
  rw [line,map_smul] at proj
  have zn:‖z‖=|t| * ‖π n‖:=by
    rw [←(normalReferencePlaneCoordinates uN).norm_map z,←proj,norm_smul,Real.norm_eq_abs]
  have dp:0<D:=pos_of_mem_ball hz
  have le:=G.complexPosition_variation uN (mem_ball_self (x:=(0:ℂ)) dp) hz
  rw [line,norm_smul,Real.norm_eq_abs,un,mul_one,sub_zero,zn] at le
  have small:=mul_le_mul_of_nonneg_left πn (abs_nonneg t)
  apply abs_eq_zero.mp
  linarith [abs_nonneg t]

theorem true_component_contains_only_one_transverse_normal_height
    {s:PaperSurface} {a:ℝ} (ap:0<a) {N:s.carrier→E3} {p q:s.carrier} {B D ρ:ℝ}
    (G:UniformTangentGraph (fun v=>a • s.position v) N p B D) (unit:‖N p‖=1)
    {x n:E3} (un:‖n‖=1) {σ:ℝ} (tilt:‖n-σ • N p‖≤1/4) (ep:0<ρ) (room:4*ρ<D)
    (pc:dist (a • coordinateToEuclidean (s.position p)) x<ρ)
    (inside:q∈connectedComponentIn ((fun v=>a • coordinateToEuclidean (s.position v)) ⁻¹' ball x (2*ρ)) p)
    {b c:ℝ} (pHit:a • coordinateToEuclidean (s.position p)=x+b • n) (qHit:a • coordinateToEuclidean (s.position q)=x+c • n):
    b=c:=by
  obtain ⟨z,hz,e⟩:=raw_tangent_disk_traps_connected_component ap G unit ep room pc inside
  have qz:G.complexPosition unit z=a • coordinateToEuclidean (s.position q):=by
    change coordinateToEuclidean (a • s.position (G.complexParameter unit z))=_
    rw [e,map_smul]
  have pq:G.complexPosition unit 0=a • coordinateToEuclidean (s.position p):=by rw [G.complexPosition_zero,map_smul]
  have eq:G.complexPosition unit z-G.complexPosition unit 0=(c-b) • n:=by rw [qz,pq,pHit,qHit,sub_smul];abel
  exact (sub_eq_zero.mp (tangent_disk_center_has_only_one_transverse_normal_hit G unit un tilt (closedBall_subset_ball room hz) eq)).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_component_contains_only_one_transverse_normal_height
