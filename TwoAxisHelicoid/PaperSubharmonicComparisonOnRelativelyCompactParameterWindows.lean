import TwoAxisHelicoid.PaperCKMRWeakComparison
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Bornology Laplacian
open scoped Topology ContDiff

/-- Weak maximum comparison in a relatively compact open parameter
window, without smoothness or regularity of its boundary. -/
theorem nonpositive_subharmonic_on_compact_parameter_window
    {U:Set ℂ}(op:IsOpen U)(compact:IsCompact (closure U))
    {g:ℂ→ℝ}(gc:ContinuousOn g (closure U))
    (lap:∀z∈U,AnalyticAt ℝ g z ∧ 0≤(Δ g) z)
    (edge:∀z∈closure U,z∉U→g z≤0):∀z∈U,g z≤0:=by
  let f:ℂ→ℝ:= -g
  have fc:ContinuousOn f (closure U):=gc.neg
  obtain ⟨B,bound⟩:=(compact.image_of_continuousOn fc).bddBelow
  have comp:=bounded_chart_weak_exhaustion_comparison (K:=closure U) (f:=f) (F:=fun _=>0) op
    (compact.isBounded.subset subset_closure) compact fc
    (fun z hz no=>neg_nonneg.mpr (edge z hz no)) (fun z hz=>by
      obtain ⟨ag,sg⟩:=lap z hz
      refine ⟨ag.neg,?_⟩
      dsimp only [f]
      rw [laplacian_neg]
      exact neg_nonpos.mpr sg)
    ⟨B,fun z hz=>bound (mem_image_of_mem f (subset_closure hz))⟩
    (fun _ hz bad=>False.elim (bad (subset_closure hz))) (fun z hf=>by
      left
      intro ε ep
      have lower:0≤f z:=neg_nonneg.mpr (edge z hf.1 (fun h=>hf.2 (by simpa only [op.interior_eq] using h)))
      have near:=((fc z hf.1).tendsto).eventually (Ioi_mem_nhds (show -ε<f z by linarith))
      exact (near.filter_mono (nhdsWithin_mono _ subset_closure)).mono (fun _ hu=>le_of_lt hu))
  exact fun z hz=>neg_nonneg.mp (comp z hz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonpositive_subharmonic_on_compact_parameter_window
