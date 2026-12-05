import TwoAxisHelicoid.PaperNoncoreDiskTangentApproximation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- Fixed compact tangent disks converging in normal and based at their radial
unit normals recover every point of the full affine plane at distance one. -/
theorem converging_radial_tangent_disks_fill_offset_plane
    {M:Type*} (Y:ℕ→M→E3) (V:ℕ→Set M) (v:ℕ→E3) {n:E3} (vc:Tendsto v atTop (𝓝 n))
    (ones:∀ᶠ i in atTop,‖v i‖=1)
    (charts:∀T:ℝ,0<T→∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∀u:E3,‖u‖<T→inner ℝ u (v i)=0→
      ∃q∈V i,dist (Y i q) (v i+u)<η):
    ∀x:E3,inner ℝ x n=1→∀η:ℝ,0<η→∀ᶠ i:ℕ in atTop,∃q∈V i,dist (Y i q) x<η:=by
  have un:‖n‖=1:=tendsto_nhds_unique vc.norm (tendsto_const_nhds.congr' (ones.mono fun i h=>h.symm))
  intro x level η ep
  let w:=x-n
  have ort:inner ℝ w n=0:=by dsimp [w];rw [inner_sub_left,real_inner_self_eq_norm_sq,un,level];norm_num
  let u:=fun i=>w-(inner ℝ w (v i)) • v i
  have coeff:Tendsto (fun i=>inner ℝ w (v i)) atTop (𝓝 0):=ort ▸ (tendsto_const_nhds (x:=w)).inner vc
  have correction:Tendsto (fun i=>(inner ℝ w (v i)) • v i) atTop (𝓝 0):=by simpa only [zero_smul] using coeff.smul vc
  have uv:Tendsto u atTop (𝓝 w):=by simpa only [sub_zero] using (tendsto_const_nhds (x:=w)).sub correction
  have total:Tendsto (fun i=>v i+u i) atTop (𝓝 x):=by simpa only [w,add_sub_cancel] using vc.add uv
  have es:0<η/2:=by positivity
  filter_upwards [ones, uv.norm.eventually (gt_mem_nhds (show ‖w‖<‖w‖+1 by linarith)),
    (Metric.tendsto_nhds.mp total) (η/2) es,charts (‖w‖+1) (by positivity) (η/2) es] with i vi ui small h
  have tangent:inner ℝ (u i) (v i)=0:=by
    dsimp [u]
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,vi];ring
  obtain ⟨q,hq,hx⟩:=h _ ui tangent
  refine ⟨q,hq,?_⟩
  linarith only [dist_triangle (Y i q) (v i+u i) x,hx,small]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.converging_radial_tangent_disks_fill_offset_plane
