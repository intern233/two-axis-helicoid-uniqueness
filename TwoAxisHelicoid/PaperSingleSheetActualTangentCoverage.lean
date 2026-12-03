import TwoAxisHelicoid.PaperSingleSheetNearestPointCoverage
import TwoAxisHelicoid.SheetGraphOverPlane
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- A true tangent-plane graph covers all surface points in the smaller
ambient ball when the surface has no short second normal intersection. -/
theorem actual_tangent_graph_covers_normal_separated_ball
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y:M→Fin 3→ℝ} {N:M→E3} {p:M}
    {B D ρ r:ℝ} (G:UniformTangentGraph Y N p B D) (emb:IsEmbedding Y)
    (regular:∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    {x:E3} (rp:0<ρ) (small:5*ρ<D) (sepRoom:4*ρ≤r) (center:dist (coordinateToEuclidean (Y p)) x<ρ)
    (sep:∀ u q:M,∀ t:ℝ,dist (coordinateToEuclidean (Y u)) x<r → t≠0 → |t|<r →
      coordinateToEuclidean (Y q)≠coordinateToEuclidean (Y u)+t • N u) :
    ∀ q:M, dist (coordinateToEuclidean (Y q)) x<ρ →
      ∃ z∈ball (0:ℂ) (5*ρ),G.complexParameter (unit p) z=q := by
  let d:=5*ρ
  let H:=G.complexPosition (unit p)
  have dp:0<d:=mul_pos (by norm_num) rp
  have room:closedBall (0:ℂ) d⊆ball 0 D:=closedBall_subset_ball small
  have rank (z:ℂ) (hz:z∈ball 0 d):Injective (fderiv ℝ H z):=by
    intro v w eq
    have h:=G.complexPosition_speed_lower (unit p) (room (ball_subset_closedBall hz)) (v-w)
    change ‖v-w‖≤‖fderiv ℝ H z (v-w)‖ at h
    rw [map_sub,eq,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have boundary (z:ℂ) (hz:z∈sphere 0 d):4*ρ≤dist (H z) x:=by
    have len:‖z‖=d:=by simpa only [dist_zero_right] using mem_sphere.mp hz
    have big:z∈ball 0 D:=room (mem_closedBall.mpr (mem_sphere.mp hz).le)
    let u:=normalReferencePlaneCoordinates (unit p) z
    let K:=normalReferencePlane (N p)
    have pr:K.orthogonalProjectionOnto (H z-coordinateToEuclidean (Y p))=u:=
      G.projection u ((normalReferencePlaneCoordinates_ball (unit p)).mpr big)
    have bound:=K.norm_orthogonalProjectionOnto_apply_le (H z-coordinateToEuclidean (Y p))
    rw [pr] at bound
    have ub:‖u‖=‖z‖:=(normalReferencePlaneCoordinates (unit p)).norm_map z
    rw [ub,len,←dist_eq_norm] at bound
    have tri:=dist_triangle (H z) x (coordinateToEuclidean (Y p))
    rw [dist_comm x (coordinateToEuclidean (Y p))] at tri
    change 5*ρ≤_ at bound
    linarith
  have cover:=physical_nearby_points_covered_by_single_normal_separated_disk
    (coordinateToEuclidean ∘ Y) N (G.complexParameter (unit p)) x d ρ r dp rp sepRoom sep
    (fun z hz=>(G.complexPosition_smooth (unit p) (room hz)).continuousAt.continuousWithinAt)
    (fun z hz=>(G.complexPosition_smooth (unit p) (room (ball_subset_closedBall hz))).differentiableAt (by simp))
    rank (fun z _=>unit _) (fun z hz v=>by rw [real_inner_comm];exact G.complexPosition_tangent (unit p) emb regular orth (room (ball_subset_closedBall hz)) v)
    (by simpa only [Function.comp_apply,G.complexParameter_zero] using center) boundary
  intro q hq
  obtain ⟨z,hz,eq⟩:=cover q hq
  exact ⟨z,hz,emb.injective (surfaceCartesianEquiv.symm.injective eq)⟩
end
end TwoAxisHelicoid.Paper
