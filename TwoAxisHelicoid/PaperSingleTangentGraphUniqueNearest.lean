import TwoAxisHelicoid.PaperNearestDiskPushOffTransverse
import TwoAxisHelicoid.SheetGraphOverPlane
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

/-- Taylor control of the chord on a true regular tangent graph. The
orthogonal projection is the parameter, giving the sharp lower chord bound. -/
theorem actual_tangent_graph_chord_and_quadratic_remainder
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y:M→Fin 3→ℝ} {N:M→E3} {p:M}
    {B D:ℝ} (G:UniformTangentGraph Y N p B D) (unit:‖N p‖=1) (Bp:0≤B)
    {u v:ℂ} (hu:u∈ball 0 D) (hv:v∈ball 0 D) :
    ‖v-u‖≤‖G.complexPosition unit v-G.complexPosition unit u‖ ∧
    ‖G.complexPosition unit v-G.complexPosition unit u-fderiv ℝ (G.complexPosition unit) u (v-u)‖≤8*B*‖v-u‖^2 := by
  let F:=G.complexPosition unit
  let K:=normalReferencePlane (N p)
  let e:=normalReferencePlaneCoordinates unit
  have proj (z:ℂ) (hz:z∈ball 0 D):K.orthogonalProjectionOnto (F z-coordinateToEuclidean (Y p))=e z:=
    G.projection _ ((normalReferencePlaneCoordinates_ball unit).mpr hz)
  have sub:K.orthogonalProjectionOnto (F v-F u)=e (v-u):=by
    rw [show F v-F u=(F v-coordinateToEuclidean (Y p))-(F u-coordinateToEuclidean (Y p)) by abel,map_sub,proj v hv,proj u hu,map_sub]
  have lower:=K.norm_orthogonalProjectionOnto_apply_le (F v-F u)
  rw [sub,e.norm_map] at lower
  refine ⟨lower,?_⟩
  let A:=ball (0:ℂ) D ∩ closedBall u ‖v-u‖
  have uc:u∈A:=⟨hu,mem_closedBall_self (norm_nonneg _)⟩
  have vc:v∈A:=⟨hv,mem_closedBall.mpr (le_of_eq (dist_eq_norm _ _))⟩
  have bound (z:ℂ) (hz:z∈A):‖fderiv ℝ F z-fderiv ℝ F u‖≤8*B*‖v-u‖:=by
    have h:‖z-u‖≤‖v-u‖:=by simpa only [dist_eq_norm] using mem_closedBall.mp hz.2
    exact (G.complexPosition_derivative_variation unit Bp hu hz.1).trans (mul_le_mul_of_nonneg_left h (by positivity))
  have rem:=((convex_ball (0:ℂ) D).inter (convex_closedBall u ‖v-u‖)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz=>(G.complexPosition_smooth unit hz.1).differentiableAt (by simp)) bound uc vc
  exact rem.trans (le_of_eq (by ring))

/-- Two nearest points on one true tangent graph coincide if their
distance to the query is less than one sixteenth of the curvature scale. -/
theorem actual_tangent_graph_nearest_point_unique
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y:M→Fin 3→ℝ} {N:M→E3} {p:M}
    {B D:ℝ} (G:UniformTangentGraph Y N p B D) (unit:‖N p‖=1) (Bp:0≤B)
    {u v:ℂ} (hu:u∈ball 0 D) (hv:v∈ball 0 D) {y:E3}
    (nearest:∀ᶠ z in 𝓝 u,dist y (G.complexPosition unit u)≤dist y (G.complexPosition unit z))
    (same:dist y (G.complexPosition unit u)=dist y (G.complexPosition unit v))
    (small:16*B*dist y (G.complexPosition unit u)<1) : u=v := by
  let F:=G.complexPosition unit
  let n:=y-F u
  let Δ:=F v-F u
  let w:=v-u
  let r:=Δ-fderiv ℝ F u w
  obtain ⟨low,err⟩:=actual_tangent_graph_chord_and_quadratic_remainder G unit Bp hu hv
  change ‖w‖≤‖Δ‖ at low
  change ‖r‖≤8*B*‖w‖^2 at err
  have orth:⟪n,fderiv ℝ F u w⟫_ℝ=0:=nearest_disk_connector_normal ((G.complexPosition_smooth unit hu).differentiableAt (by simp)) nearest w
  have split:⟪n,Δ⟫_ℝ=⟪n,r⟫_ℝ:=by
    change ⟪n,Δ⟫_ℝ=⟪n,Δ-fderiv ℝ F u w⟫_ℝ
    rw [inner_sub_right n Δ,orth,sub_zero]
  have rhs:‖n‖=‖n-Δ‖:=by
    rw [dist_eq_norm,dist_eq_norm] at same
    change ‖y-F u‖=‖(y-F u)-(F v-F u)‖
    rw [show (y-F u)-(F v-F u)=y-F v by abel]
    exact same
  have identity:‖Δ‖^2=2*⟪n,r⟫_ℝ:=by
    have h:=norm_sub_sq_real n Δ
    rw [←rhs,split] at h
    linarith
  have cc:=real_inner_le_norm n r
  have magn:=mul_le_mul_of_nonneg_left err (norm_nonneg n)
  have len:‖w‖^2≤‖Δ‖^2:=pow_le_pow_left₀ (norm_nonneg _) low 2
  change 16*B*dist y (F u)<1 at small
  rw [dist_eq_norm] at small
  change 16*B*‖n‖<1 at small
  by_contra ne
  have wp:0<‖w‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun e=>ne e.symm)))
  have impossible:=mul_lt_mul_of_pos_right small wp
  nlinarith only [identity,cc,magn,len,impossible]
end
end TwoAxisHelicoid.Paper
