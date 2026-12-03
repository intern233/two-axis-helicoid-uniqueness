import TwoAxisHelicoid.PaperExactNormalPlaque
import TwoAxisHelicoid.PaperPlaqueNormalAngle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y:M→Fin 3→ℝ} {N:M→E3} {p:M} {B r:ℝ}

theorem actual_plaque_projection_match_inner_eighth (G:UniformTangentGraph Y N p B r) (rp:0<r)
    {x:E3} {v:normalReferencePlane (N p)} (hv:v∈ball 0 (r/8))
    (near:dist (coordinateToEuclidean (Y (G.parameter v))) x<r/8) :
    let u:=(normalReferencePlane (N p)).orthogonalProjectionOnto (x-coordinateToEuclidean (Y p))
    u∈ball 0 (r/4) ∧
      dist (coordinateToEuclidean (Y (G.parameter u))) x≤3*dist (coordinateToEuclidean (Y (G.parameter v))) x := by
  let K:=normalReferencePlane (N p)
  let π:=K.orthogonalProjectionOnto
  let h:=coordinateToEuclidean ∘ Y ∘ G.parameter
  let u:=π (x-coordinateToEuclidean (Y p))
  have vr:v∈ball 0 r:=ball_subset_ball (by linarith) hv
  have proj:π (h v-coordinateToEuclidean (Y p))=v:=G.projection v vr
  have coord : u-v=π (x-h v):=by
    change π (x-coordinateToEuclidean (Y p))-v=π (x-h v)
    calc
      _ = π (x-coordinateToEuclidean (Y p))-π (h v-coordinateToEuclidean (Y p)):=congrArg (fun q:K=>π (x-coordinateToEuclidean (Y p))-q) proj.symm
      _ = π (x-h v):=by rw [←map_sub];congr 1;abel
  have close:‖u-v‖≤dist (h v) x:=by
    rw [coord,dist_comm,dist_eq_norm]
    exact K.norm_orthogonalProjectionOnto_apply_le _
  have hsub:‖u‖≤‖u-v‖+‖v‖:=by simpa only [sub_add_cancel] using norm_add_le (u-v) v
  change dist (h v) x<r/8 at near
  have hsmall:u∈ball 0 (r/4):=mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hv])
  have ur:u∈ball 0 r:=ball_subset_ball (by linarith) hsmall
  have op (u:K) (hu:u∈ball 0 r):‖fderiv ℝ h u‖≤2:=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (G.speed u hu)
  have d:‖h u-h v‖≤2*‖u-v‖:=(convex_ball (0:K) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy=>(G.smooth y hy).differentiableAt (by simp)) op vr ur
  refine ⟨hsmall,?_⟩
  change dist (h u) x≤3*dist (h v) x
  have tri:=dist_triangle (h u) (h v) x
  rw [dist_eq_norm (h u) (h v)] at tri
  linarith

/-- Coherent physical approximation is sufficient to construct one normal graph in a fixed retained original sheet. The uniqueness recovers the exact given seed whenever its physical coordinate is already on a normal fiber. -/
theorem retained_hits_give_exact_normal_section {Z:Type*} [TopologicalSpace Z] [T2Space Z]
    (G:UniformTangentGraph Y N p B r) (unit:‖N p‖=1) {K:Set Z} (cK:IsCompact K)
    {h:ℝ} (hp:0<h) (room:h<r/2) (X V:Z→E3) (cx:ContinuousOn X K) (cv:ContinuousOn V K)
    {v:E3} (near:coreNormalDistance (N p) v<1/16) (vary:∀ z∈K,‖V z-v‖<1/16)
    (hits:∀ z∈K,∃ q∈G.parameter '' ball 0 (r/8),dist (coordinateToEuclidean (Y q)) (X z)<h/16) :
    ∃ u:Z→ℝ,∃ f:Z→M,ContinuousOn u K ∧ ContinuousOn f K ∧ ∀ z∈K,
      u z∈Icc (-h) h ∧ f z∈G.parameter '' ball 0 r ∧
      coordinateToEuclidean (Y (f z))=X z+u z • V z ∧
      ∀ t∈Icc (-h) h,∀ q∈G.parameter '' ball 0 r,coordinateToEuclidean (Y q)=X z+t • V z →
        t=u z ∧ q=f z := by
  have angle (z:Z) (hz:z∈K):=plaque_directed_normal_bounds unit near (vary z hz)
  apply exact_normal_section_of_retained_plaque G unit cK hp room X V cx cv (fun z hz=>(angle z hz).1) (fun z hz=>(angle z hz).2)
  intro z hz
  obtain ⟨_,⟨w,hw,rfl⟩,raw⟩:=hits z hz
  have q:=actual_plaque_projection_match_inner_eighth G (by linarith) hw (raw.trans (by linarith))
  exact ⟨q.1,q.2.trans (by linarith)⟩

end TwoAxisHelicoid.Paper
