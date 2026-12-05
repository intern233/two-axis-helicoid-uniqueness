import TwoAxisHelicoid.PaperBlowdownUniformCollarLocalization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function Topology
open scoped Topology
/-- Compactness of the actual collar complement gives a single physical
projection cutoff for the entire surface, hence for all the sheets chosen
after that cutoff. It also works for either sign of the projected coordinate. -/
theorem all_material_points_at_large_projected_radius_lie_in_each_prescribed_original_end_collar
    {M:Set E3}(d:OpenPartialHomeomorph M ℂ){r R:ℝ}(core:IsCompact d.sourceᶜ)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})(atR:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    (P:E3→L[ℝ]E3){t:ℝ}(rt:r<t):
    ∃B:ℝ,0<B ∧ ∀p:M,B≤‖P (p:E3)‖→p∈d.source ∧ r<‖d p‖ ∧ ‖d p‖<t:=by
  have tail:∀ᶠ p:M in cocompact M,p∈d.source ∧ ‖d p‖<t:=by
    apply Filter.Eventually.and _ (atR.eventually_lt_const rt)
    simpa using core.compl_mem_cocompact
  obtain ⟨K,ck,good⟩:=Filter.mem_cocompact.mp tail
  obtain ⟨A,bound⟩:=ck.exists_bound_of_continuousOn (P.continuous.comp (continuous_subtype_val:Continuous (Subtype.val:M→E3))).continuousOn
  refine ⟨max A 0+1,by have:=le_max_right A 0;linarith,?_⟩
  intro p far
  have outside:p∉K:=by
    intro pk
    have h:=bound p pk
    change ‖P (p:E3)‖≤A at h
    linarith [le_max_left A 0]
  obtain ⟨inside,small⟩:=good outside
  have inTarget:=d.map_source inside
  rw [target] at inTarget
  exact ⟨inside,inTarget.1,small⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_material_points_at_large_projected_radius_lie_in_each_prescribed_original_end_collar
