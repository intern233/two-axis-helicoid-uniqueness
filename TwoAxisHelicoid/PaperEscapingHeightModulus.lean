import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology Bornology
open scoped Topology

private theorem max_on_closed_annular_band {f : ℂ → ℂ} {a b C : ℝ} (hab : a < b)
    (hf : ∀ z : ℂ, ‖z‖ ∈ Icc a b → DifferentiableAt ℂ f z)
    (hin : ∀ z : ℂ, ‖z‖ = a → ‖f z‖ ≤ C)
    (hout : ∀ z : ℂ, ‖z‖ = b → ‖f z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ∈ Ioo a b) :
    ‖f z‖ ≤ C := by
  let U := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have hsub : closure U ⊆ (fun z : ℂ => ‖z‖) ⁻¹' Icc a b :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_norm)
  apply norm_le_of_forall_mem_frontier_norm_le (U := U)
    (isBounded_ball.subset (show U ⊆ ball (0 : ℂ) b from fun _ h => mem_ball_zero_iff.mpr h.2))
    ⟨fun u hu => (hf u (Ioo_subset_Icc_self hu)).differentiableWithinAt,
      fun u hu => (hf u (hsub hu)).continuousAt.continuousWithinAt⟩ _ (subset_closure hz)
  intro u hu
  have h := continuous_norm.frontier_preimage_subset (Ioo a b) hu
  change ‖u‖ ∈ frontier (Ioo a b) at h
  rw [frontier_Ioo hab] at h
  rcases h with h | h
  · exact hin u h
  · exact hout u h

/-- A holomorphic scalar function on a round annular collar that escapes in norm
uniformly toward its inner end forces the inner radius to vanish. The function
may have critical points and need not be injective. -/
theorem inner_radius_eq_zero_of_holomorphic_escape {r R : ℝ} (hr0 : 0 ≤ r) (hR : r < R)
    (w : ℂ → ℂ) (hol : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < R → DifferentiableAt ℂ w z)
    (escape : ∀ K : ℝ, ∃ s > r, ∀ z : ℂ, r < ‖z‖ → ‖z‖ < s → K < ‖w z‖) :
    r = 0 := by
  by_contra hne
  have hr : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hne)
  obtain ⟨s, hs, large⟩ := escape 1
  obtain ⟨T, hrT, hTm⟩ := exists_between (lt_min hR hs)
  have hT := lt_min_iff.mp hTm
  obtain ⟨u, hru, huT⟩ := exists_between hrT
  have hu : 0 < u := hr.trans hru
  have hTpos : 0 < T := hu.trans huT
  let z₀ : ℂ := (u : ℂ)
  have hz₀ : ‖z₀‖ = u := by simp [z₀, abs_of_pos hu]
  have hbig : 1 < ‖w z₀‖ := large z₀ (by rwa [hz₀]) (by rw [hz₀]; exact huT.trans hT.2)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖w z₀‖ ((one_lt_div hu).mpr huT)
  obtain ⟨s', hs', veryLarge⟩ := escape ((T / r) ^ N)
  obtain ⟨b, hb, hbm⟩ := exists_between (lt_min hru hs')
  have hbt := lt_min_iff.mp hbm
  have hbT : b < T := hbt.1.trans huT
  let f := fun z : ℂ => ((T : ℂ)/z)^N / w z
  have calcNorm (z : ℂ) : ‖f z‖ = (T/‖z‖)^N / ‖w z‖ := by
    simp [f, norm_pow, abs_of_pos hTpos]
  have wlarge (z : ℂ) (h : ‖z‖ ∈ Icc b T) : 1 < ‖w z‖ :=
    large z (hb.trans_le h.1) (h.2.trans_lt hT.2)
  have diff (z : ℂ) (h : ‖z‖ ∈ Icc b T) : DifferentiableAt ℂ f z := by
    have hz : z ≠ 0 := norm_pos_iff.mp ((hr.trans hb).trans_le h.1)
    exact ((((differentiableAt_const (T : ℂ)).div differentiableAt_id hz).pow N).div
      (hol _ (hb.trans_le h.1) (h.2.trans_lt hT.1))
      (norm_pos_iff.mp (zero_lt_one.trans (wlarge z h))))
  have hl (z : ℂ) (hz : ‖z‖ = b) : ‖f z‖ ≤ 1 := by
    rw [calcNorm, hz, div_le_one (zero_lt_one.trans (wlarge z (by rw [hz]; exact ⟨le_rfl, hbT.le⟩)))]
    have h' : (T/r)^N < ‖w z‖ := veryLarge z (by rwa [hz]) (by rw [hz]; exact hbt.2)
    exact (pow_le_pow_left₀ (div_nonneg hTpos.le (hr.trans hb).le) (div_le_div_of_nonneg_left hTpos.le hr hb.le) N).trans h'.le
  have hh (z : ℂ) (hz : ‖z‖ = T) : ‖f z‖ ≤ 1 := by
    rw [calcNorm, hz, div_self hTpos.ne', one_pow, div_le_one]
    · exact (wlarge z (by rw [hz]; exact ⟨hbT.le, le_rfl⟩)).le
    · exact zero_lt_one.trans (wlarge z (by rw [hz]; exact ⟨hbT.le, le_rfl⟩))
  have hbnd := max_on_closed_annular_band hbT diff hl hh (z := z₀) (by rw [hz₀]; exact ⟨hbt.1, huT⟩)
  rw [calcNorm, hz₀, div_le_one (zero_lt_one.trans hbig)] at hbnd
  exact (not_lt_of_ge hbnd) hN

end TwoAxisHelicoid.Paper
