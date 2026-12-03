import TwoAxisHelicoid.PaperPositiveRegionGrowth

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

private theorem exterior_positive_real_growth {F : ℂ → ℂ} {r R c C : ℝ}
    (hr : r<R) (hR : 0<R) (cc : 0≤C)
    (hol : ∀ z : ℂ, r<‖z‖ → DifferentiableAt ℂ F z)
    (core : ∀ z : ℂ, ‖z‖=R → (F z).re<c)
    (level : ∀ z : ℂ, R<‖z‖ → (F z).re=c → ‖deriv F z‖≤C) :
    ∀ z : ℂ, R<‖z‖ → (F z).re ≤ c + 2*‖z‖*C := by
  let u := fun z : ℂ => (F z).re
  let U := {z : ℂ | R<‖z‖} ∩ u ⁻¹' Ioi c
  have op : IsOpen U := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (continuous_re.continuousAt.comp (hol z (hr.trans hz)).continuousAt).continuousWithinAt)
    (isOpen_lt continuous_const continuous_norm) isOpen_Ioi
  let f := fun z : ℂ => F z-(c:ℂ)
  have df : DifferentiableOn ℂ f U := fun z hz =>
    ((hol z (hr.trans hz.1)).sub_const (c:ℂ)).differentiableWithinAt
  have pos (p : ℂ) (hp : p∈U) : 0<(f p).re := by
    simpa only [f,sub_re,ofReal_re,sub_pos] using (show c<(F p).re from hp.2)
  have boundary (q : ℂ) (bq : q∈frontier U) : (f q).re=0 ∧ DifferentiableAt ℂ f q ∧ ‖deriv f q‖≤C := by
    have freq := mem_closure_iff_frequently.mp bq.1
    have qr : R≤‖q‖ := by
      apply closure_minimal (t := {z : ℂ | R≤‖z‖}) (fun z (h : z∈U) => (show R<‖z‖ from h.1).le) (isClosed_le continuous_const continuous_norm) bq.1
    have d := hol q (hr.trans_le qr)
    have cont := continuous_re.continuousAt.comp d.continuousAt
    have above : c≤(F q).re := by
      by_contra! low
      obtain ⟨p,hp,below⟩ := (freq.and_eventually (cont.tendsto.eventually (gt_mem_nhds low))).exists
      exact (not_lt_of_ge (show c≤(F p).re from hp.2.le)) below
    have strict : R<‖q‖ := qr.lt_of_ne (fun eq => above.not_gt (core q eq.symm))
    have e : (F q).re=c := by
      apply le_antisymm _ above
      by_contra! high
      exact bq.2 (op.interior_eq.symm ▸ (show q∈U from ⟨strict,high⟩))
    refine ⟨by simp [f,e],d.sub_const _,?_⟩
    have h := (d.hasDerivAt.sub_const (c:ℂ)).deriv
    change deriv (fun z => F z-(c:ℂ)) q = _ at h
    exact h ▸ level q strict e
  intro z hz
  by_cases high : c<(F z).re
  · have out : (0:ℂ)∉U := fun h => (not_lt_of_ge hR.le) (by simpa using h.1)
    have h := positive_region_growth_from_level_derivative op df pos boundary out z ⟨hz,high⟩
    simp only [f,sub_re,ofReal_re,dist_zero_right] at h
    linarith
  · exact (le_of_not_gt high).trans (le_add_of_nonneg_right (by positivity))

/-- On an exterior height disk, control of the holomorphic derivative only on
the two boundary levels Re F=±c gives linear growth of the absolute real part. -/
theorem exterior_real_growth_from_two_levels {F : ℂ → ℂ} {r R c C : ℝ}
    (hr : r<R) (hR : 0<R) (cc : 0≤C) (cp : 0≤c)
    (hol : ∀ z : ℂ, r<‖z‖ → DifferentiableAt ℂ F z)
    (core : ∀ z : ℂ, ‖z‖=R → |(F z).re|<c)
    (level : ∀ z : ℂ, R<‖z‖ → |(F z).re|=c → ‖deriv F z‖≤C) :
    ∀ z : ℂ, R<‖z‖ → |(F z).re|≤c+2*‖z‖*C := by
  have plus := exterior_positive_real_growth hr hR cc hol (fun z h => (le_abs_self _).trans_lt (core z h))
    (fun z hz eq => level z hz (by rw [eq,abs_of_nonneg cp]))
  have minus := exterior_positive_real_growth (F := fun z => -F z) hr hR cc (fun z h => (hol z h).neg)
    (fun z h => by simpa only [neg_re] using (neg_le_abs _).trans_lt (core z h))
    (fun z hz eq => by
      have neg : (F z).re = -c := by simpa only [neg_re,neg_eq_iff_eq_neg] using eq
      rw [show deriv (fun z => -F z) z = -deriv F z from (hol z (hr.trans hz)).hasDerivAt.neg.deriv,norm_neg]
      exact level z hz (by rw [neg,abs_neg,abs_of_nonneg cp]))
  intro z hz
  exact abs_le.mpr ⟨neg_le.mp (minus z hz),plus z hz⟩

end TwoAxisHelicoid.Paper
