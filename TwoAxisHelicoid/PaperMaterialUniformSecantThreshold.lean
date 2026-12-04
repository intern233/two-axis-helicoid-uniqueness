import TwoAxisHelicoid.PaperPhysicalSecantOnCompact
set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped NormalGraphNorms
open Set Complex Filter Metric Topology MeasureTheory
open scoped Topology ContDiff Interval

/-- The single threshold on a compact union of charts controls the original graph Hessian pointwise. The graph functions need only be small at the point under consideration. -/
theorem physical_secant_pointwise_on_compact {U K:Set ℂ} (op:IsOpen U) (kc:IsCompact K) (sub:K⊆U)
    (F:ℂ→PhysicalNormalFrameData) (c:ContinuousOn F U) (g:∀ z∈U,0<(F z).1) {ε:ℝ} (ep:0<ε) :
    ∃ δ:ℝ,0<δ ∧ ∀ z∈K,∀ u v:ℂ→ℝ,
      (|u z|+‖fderiv ℝ u z‖<δ ∧ |v z|+‖fderiv ℝ v z‖<δ) →
      (∀ t∈Icc (0:ℝ) 1,0<heightGramFamily (F z) (graphJetSegment (graphHeightJet u z) (graphHeightJet v z) t)) ∧
        ‖physicalSecantOn F u v z-heightAreaFamilyHessian (F z) 0‖≤ε := by
  obtain ⟨d,dp,small⟩:=small_physical_jet_hessian kc (fun z hz=>c.continuousAt (op.mem_nhds (sub hz))) (fun z hz=>g z (sub hz)) ep
  refine ⟨d/4,by positivity,?_⟩
  intro z hz u v tiny
  have nj (w:ℂ→ℝ) (sz:|w z|+‖fderiv ℝ w z‖<d/4):‖graphHeightJet w z‖<d/4:=by
    change max ‖w z‖ ‖fderiv ℝ w z‖<d/4
    rw [max_lt_iff,Real.norm_eq_abs]
    exact ⟨by linarith [norm_nonneg (fderiv ℝ w z)],by linarith [abs_nonneg (w z)]⟩
  let j:=graphJetSegment (graphHeightJet u z) (graphHeightJet v z)
  have st (t:ℝ) (ht:t∈Icc (0:ℝ) 1):=small z hz (j t)
    (graph_segment_stays_small (nj u tiny.1) (nj v tiny.2) ht)
  refine ⟨fun t ht=>(st t ht).1,?_⟩
  apply unit_average_norm_distance (G:=fun t=>heightAreaFamilyHessian (F z) (j t)) _ (fun t ht=>(st t ht).2.le)
  intro t ht
  have cont:=height_area_family_hessian_continuous (g z (sub hz)) (st t ht).1
  exact (cont.comp (f:=fun y : ℝ => (F z,j y)) (x:=t) (continuousAt_const.prodMk (graphJetSegment_hasDerivAt _ _ t).continuousAt)).continuousWithinAt

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_secant_pointwise_on_compact
