import TwoAxisHelicoid.UniformMinimalTangentGraph
import TwoAxisHelicoid.PaperStatements

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff RealInnerProductSpace

variable {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y:M→Fin 3→ℝ} {N:M→E3} {p:M} {B r:ℝ}

/-- The original uniform tangent graph supplies an explicitly chosen,
continuous point above each near target. Its physical distance is at
most three times the error of any available approximate point. -/
theorem actual_plaque_projection_match (G:UniformTangentGraph Y N p B r) (rp:0<r)
    {x:E3} {v:normalReferencePlane (N p)} (hv:v∈ball 0 (r/16))
    (near:dist (coordinateToEuclidean (Y (G.parameter v))) x<r/16) :
    let u:=(normalReferencePlane (N p)).orthogonalProjectionOnto (x-coordinateToEuclidean (Y p))
    u∈ball 0 (r/8) ∧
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
  change dist (h v) x<r/16 at near
  have hsmall:u∈ball 0 (r/8):=mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hv])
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

/-- Uniform spatial hits in an actual retained plaque produce one coherent
continuous near parameter, by projecting the entire target parameter
patch onto the plane of that same sheet. -/
theorem compact_plaque_has_continuous_match {Z:Type*} [TopologicalSpace Z]
    (G:UniformTangentGraph Y N p B r) (rp:0<r) (X:Z→E3) {K:Set Z} (cx:ContinuousOn X K)
    {ε:ℝ} (small:ε≤r/16)
    (hits:∀ z∈K,∃ q∈G.parameter '' ball 0 (r/16),dist (coordinateToEuclidean (Y q)) (X z)<ε) :
    ∃ f:Z→M,ContinuousOn f K ∧ ∀ z∈K,f z∈G.parameter '' ball 0 (r/8) ∧
      dist (coordinateToEuclidean (Y (f z))) (X z)<3*ε := by
  let π:=(normalReferencePlane (N p)).orthogonalProjectionOnto
  let F:=fun z=>π (X z-coordinateToEuclidean (Y p))
  have cF:ContinuousOn F K:=π.continuous.comp_continuousOn (cx.sub continuousOn_const)
  have both (z:Z) (hz:z∈K): F z∈ball 0 (r/8) ∧ dist (coordinateToEuclidean (Y (G.parameter (F z)))) (X z)<3*ε:=by
    obtain ⟨_,⟨v,hv,rfl⟩,near⟩:=hits z hz
    have met:=actual_plaque_projection_match G rp hv (near.trans_le small)
    exact ⟨met.1,met.2.trans_lt (mul_lt_mul_of_pos_left near (by norm_num))⟩
  refine ⟨G.parameter ∘ F,G.continuous.comp cF (fun z hz=>ball_subset_ball (by linarith) (both z hz).1),?_⟩
  exact fun z hz=>⟨⟨F z,(both z hz).1,rfl⟩,(both z hz).2⟩

end TwoAxisHelicoid.Paper
