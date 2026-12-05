import TwoAxisHelicoid.PaperAContinuousOriginalMaterialRectangleWithExactFixedPolarProjectionAndTrueProjectionChartsIsEmbeddedAndPreservesEveryStrictHeightOrderOfItsStartingRow

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- A finite material rectangle already known on the initial window is recovered
in full by any farther continuation. Projection charts are required only on
the continued sheet. -/
theorem original_radial_graphs_with_the_same_inner_material_row_and_the_same_true_projection_agree_on_the_entire_common_radial_window
    {M T:Type*}[TopologicalSpace M][T2Space M][TopologicalSpace T]
    (P:M→ℂ)(F:C(ℝ×T,M))(G:ℝ×T→M){S R:ℝ}(gc:ContinuousOn G (Icc 1 S ×ˢ univ))
    (same:∀y,F (1,y)=G (1,y))
    (proj:∀r∈Icc (1:ℝ) (min R S),∀y,P (F (r,y))=P (G (r,y)) ∧ F (r,y)∈OriginalProjectionChartRegion P):
    ∀r∈Icc (1:ℝ) (min R S),∀y,F (r,y)=G (r,y):=by
  intro r hr y
  let c:=fun t:unitInterval=>r+(t:ℝ)*(1-r)
  have cc:Continuous c:=continuous_const.add (continuous_subtype_val.mul continuous_const)
  have win(t:unitInterval):c t∈Icc 1 (min R S):=by
    have l:=mul_nonpos_of_nonneg_of_nonpos t.2.1 (sub_nonpos.mpr hr.1)
    have h:=mul_le_mul_of_nonpos_right t.2.2 (sub_nonpos.mpr hr.1)
    dsimp [c];constructor <;> linarith only [l,h,hr.2]
  have c0:c 0=r:=by simp [c]
  have c1:c 1=1:=by simp [c]
  let f:=fun t:unitInterval=>F (c t,y)
  let g:=fun t:unitInterval=>G (c t,y)
  have fc:Continuous f:=F.continuous.comp (cc.prodMk continuous_const)
  have gcont:Continuous g:=gc.comp_continuous (cc.prodMk continuous_const) (fun t=>⟨⟨(win t).1,(win t).2.trans (min_le_right _ _)⟩,mem_univ _⟩)
  by_contra start
  have different:g 0≠f 0:=by simpa only [f,g,c0,ne_eq,eq_comm] using start
  have excluded:=two_continuous_material_lifts_of_one_path_cannot_meet_once_after_distinct_starts P gcont fc
    (fun t=>(proj _ (win t) y).1.symm)
    (by intro t;obtain ⟨e,ep,law⟩:=(proj _ (win t) y).2;exact ⟨e.source,e.open_source.mem_nhds ep,fun z hz w hw eq=>e.injOn hz hw ((law hz).symm.trans (eq.trans (law hw)))⟩) different 1
  exact excluded (by simpa only [f,g,c1] using (same y).symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_radial_graphs_with_the_same_inner_material_row_and_the_same_true_projection_agree_on_the_entire_common_radial_window
