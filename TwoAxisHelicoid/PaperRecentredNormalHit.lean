import TwoAxisHelicoid.PaperRetainedNormalSection

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped RealInnerProductSpace

/-- Recenter a retained sheet on the normal line through the limiting point. The resulting point stays in the inner eighth of the same original sheet. -/
theorem nearby_plaque_hits_fixed_normal_line {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y:M→Fin 3→ℝ} {N:M→E3} {p:M} {B r h:ℝ} (G:UniformTangentGraph Y N p B r)
    (unit:‖N p‖=1) (hp:0<h) (room:h<r/16) {x v:E3} (vu:‖v‖=1)
    (near:coreNormalDistance (N p) v<1/16) (close:dist (coordinateToEuclidean (Y p)) x<h/16) :
    ∃ q∈G.parameter '' ball 0 (r/8),∃ t:ℝ,|t|≤h ∧ coordinateToEuclidean (Y q)=x+t • v := by
  let K:Set ℂ:={0}
  have zero:(0:ℂ)∈K:=by simp [K]
  have rp:0<r:=by linarith
  obtain ⟨u,f,_,_,ev⟩:=retained_hits_give_exact_normal_section G unit (isCompact_singleton (x:=(0:ℂ))) hp (by linarith : h<r/2)
    (fun _=>x) (fun _=>v) continuousOn_const continuousOn_const near (fun _ _=>by simp)
    (fun _ _=>⟨p,⟨0,mem_ball_self (by positivity),G.center⟩,close⟩)
  obtain ⟨hin,⟨w,hw,wq⟩,physical,_⟩:=ev 0 zero
  have physical':coordinateToEuclidean (Y (f 0))=x+u 0 • v:=physical
  have bound:|u 0|≤h:=abs_le.mpr hin
  have pr:=G.projection w hw
  rw [wq,physical'] at pr
  have wd:‖w‖≤‖x+u 0 • v-coordinateToEuclidean (Y p)‖:=pr ▸ (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le _
  have tri:=norm_add_le (x-coordinateToEuclidean (Y p)) (u 0 • v)
  rw [norm_smul,Real.norm_eq_abs,vu,mul_one,show x-coordinateToEuclidean (Y p)+u 0 • v=x+u 0 • v-coordinateToEuclidean (Y p) by abel] at tri
  rw [dist_comm,dist_eq_norm] at close
  have wb:w∈ball 0 (r/8):=mem_ball_zero_iff.mpr (by linarith)
  exact ⟨f 0,⟨w,wb,wq⟩,u 0,bound,physical'⟩

end TwoAxisHelicoid.Paper
