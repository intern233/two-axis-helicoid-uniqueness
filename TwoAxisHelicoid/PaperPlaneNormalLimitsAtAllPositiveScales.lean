import TwoAxisHelicoid.PaperOpenScaleEventsForPlaneNormalSamples
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
/-- Physical sampling on every sufficiently small positive dilation,
without a subsequence or an ultrafilter. -/
def originalPlaneNormalLimitAtAllScales {P:Type*} (X N:P→E3) (n:E3):Prop:=
  ∀x:E3,inner ℝ x n=0→∀ρ ε:ℝ,0<ρ→0<ε→∃δ>0,∀b∈Ioo (0:ℝ) δ,∃p:P,
    dist (b • X p) x<ρ ∧ (‖N p-n‖<ε ∨ ‖N p+n‖<ε)

theorem all_resolution_grids_recover_normals_on_original_scales {P:Type*} (X N:P→E3) (n:E3)
    (g:ℕ→E3) (dense:∀x:E3,inner ℝ x n=0→∀r:ℝ,0<r→∃j:ℕ,dist (g j) x<r)
    (grid:∀m:ℕ,∃δ>0,∀b∈Ioo (0:ℝ) δ,b∈planeNormalSampleEvent X N n g m):
    originalPlaneNormalLimitAtAllScales X N n:=by
  intro x plane ρ ε rp ep
  obtain ⟨j,jnear⟩:=dense x plane (ρ/2) (half_pos rp)
  have shr:Tendsto (fun m:ℕ=>1/((m:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m,large,sm⟩:=((eventually_ge_atTop j).and (shr.eventually (gt_mem_nhds (lt_min (half_pos rp) ep)))).exists
  obtain ⟨δ,dp,ev⟩:=grid m
  refine ⟨δ,dp,?_⟩
  intro b hb
  obtain ⟨p,close,normal⟩:=ev b hb j large
  have sml:1/((m:ℝ)+1)<ρ/2:=sm.trans_le (min_le_left _ _)
  have sml':1/((m:ℝ)+1)<ε:=sm.trans_le (min_le_right _ _)
  exact ⟨p,by linarith [dist_triangle (b • X p) (g j) x],normal.imp (fun h=>h.trans sml') (fun h=>h.trans sml')⟩

/-- Taking any vanishing scale sequence retains the full sampling property. -/
theorem originalPlaneNormalLimitAtAllScales.on_filter {P ι:Type*} {X N:P→E3} {n:E3}
    (h:originalPlaneNormalLimitAtAllScales X N n) {a:ι→ℝ} {l:Filter ι}
    (pos:∀i,0<a i) (shr:Tendsto a l (𝓝 0)):
    ∀x:E3,inner ℝ x n=0→∀ρ ε:ℝ,0<ρ→0<ε→∀ᶠ i in l,
      ∃p:P,dist (a i • X p) x<ρ ∧ (‖N p-n‖<ε ∨ ‖N p+n‖<ε):=by
  intro x hx ρ ε rp ep
  obtain ⟨δ,dp,all⟩:=h x hx ρ ε rp ep
  exact (shr.eventually (gt_mem_nhds dp)).mono fun i sm=>all _ ⟨pos i,sm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_resolution_grids_recover_normals_on_original_scales
#print axioms TwoAxisHelicoid.Paper.originalPlaneNormalLimitAtAllScales.on_filter
