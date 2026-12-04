import TwoAxisHelicoid.PaperRawCompactSingularSlices
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function MeasureTheory
open scoped Topology NNReal ENNReal MeasureTheory

/-- A single full-measure set of heights suffices for all compact
spatial windows; an unbounded surface needs no fixed outer cutoff. -/
theorem ae_all_compact_finite_slices_of_punctured_estimates
    {S:Set E3} (h:E3→L[ℝ]ℝ)
    (localF:∀ K:Set E3,IsCompact K → (0:E3)∉K → ∀ᵐ t:ℝ,(K∩S∩h ⁻¹' {t}).Finite) :
    ∀ᵐ t:ℝ,∀ K:Set E3,IsCompact K → (K∩S∩h ⁻¹' {t}).Finite := by
  let outer (n:ℕ):=closedBall (0:E3) (n:ℝ)
  let ringSet (n:ℕ):=outer n ∩ {y:E3|1/((n:ℝ)+1)≤‖y‖}
  have comp n : IsCompact (ringSet n) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have nz n : (0:E3)∉ringSet n := by
    intro hz
    have h0:=hz.2
    change 1/((n:ℝ)+1)≤‖(0:E3)‖ at h0
    rw [norm_zero] at h0
    exact (not_le_of_gt (by positivity)) h0
  have ae := ae_all_iff.mpr fun n=>localF (ringSet n) (comp n) (nz n)
  have tne : ∀ᵐ t:ℝ,t≠0 := by simp [ae_iff]
  filter_upwards [ae,tne] with t finite tn
  intro K kc
  let J:=K∩h ⁻¹' {t}
  have jc : IsCompact J := kc.inter_right (isClosed_singleton.preimage h.continuous)
  have oz : (0:E3)∉J := by
    intro h0; apply tn
    have hh : h 0=t := h0.2
    simpa only [map_zero] using hh.symm
  have away := (jc.isClosed.isOpen_compl.mem_nhds oz)
  obtain ⟨δ,δp,avoid⟩ := Metric.mem_nhds_iff.mp away
  obtain ⟨R,bound⟩ := jc.isBounded.subset_closedBall (0:E3)
  obtain ⟨n,large⟩ := exists_nat_gt (max R (1/δ))
  have out : R<(n:ℝ) := (le_max_left _ _).trans_lt large
  have emin : 1/((n:ℝ)+1)≤δ := by
    have hi : 1/δ<(n:ℝ)+1 := lt_trans ((le_max_right _ _).trans_lt large) (by linarith)
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ δp).mp hi).le
  apply (finite n).subset
  rintro x ⟨⟨xk,xs⟩,height⟩
  have xj : x∈J := ⟨xk,height⟩
  have δx : δ≤‖x‖ := by
    by_contra! lt
    exact avoid (mem_ball_zero_iff.mpr lt) xj
  exact ⟨⟨⟨closedBall_subset_closedBall out.le (bound xj),emin.trans δx⟩,xs⟩,height⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ae_all_compact_finite_slices_of_punctured_estimates
