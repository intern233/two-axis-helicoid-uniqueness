import TwoAxisHelicoid.PaperRawHeightCompactification
import TwoAxisHelicoid.PuncturedHeightInverseExterior
import TwoAxisHelicoid.UnivalentAnalyticRegularity
import Mathlib.Analysis.Complex.AbsMax

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology Bornology Function
open scoped Topology

/-- A holomorphic inverse branch of the complex height over a full exterior disk is
enough on a round collar. Its inverse in the reciprocal target coordinate extends to
the puncture, has nonzero derivative there, and the inner radius is zero.
No coercivity of W and no end compactification are imposed. -/
theorem round_height_inverse_branch_fills_puncture {r R : ℝ} (hr : 0 ≤ r)
    (W k : ℂ → ℂ) (cw : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < R → ContinuousAt W z)
    (hk : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ k z)
    (val : ∀ᶠ z in 𝓝[≠] (0:ℂ), r < ‖k z‖ ∧ ‖k z‖ < R ∧ W (k z) = z⁻¹) :
    r = 0 ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ deriv g 0 ≠ 0 ∧
      g =ᶠ[𝓝[≠] (0:ℂ)] k ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), W (g z) = z⁻¹ := by
  have hbound : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0:ℂ)) (fun z => ‖k z - k 0‖) := by
    use R + ‖k 0‖
    change ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖k z - k 0‖ ≤ R + ‖k 0‖
    filter_upwards [val] with z h using (norm_sub_le _ _).trans (add_le_add h.2.1.le le_rfl)
  let g := Function.update k 0 (limUnder (𝓝[≠] (0:ℂ)) k)
  have hg : g =ᶠ[𝓝[≠] (0:ℂ)] k := by
    filter_upwards [self_mem_nhdsWithin] with z hz using Function.update_of_ne (show z ≠ 0 from hz) _ _
  have cont : ContinuousAt g 0 := continuousAt_update_same.mpr
    (tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hk hbound)
  have an : AnalyticAt ℂ g 0 := by
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ cont
    filter_upwards [hk,self_mem_nhdsWithin] with z hdz hn
    apply hdz.congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds hn] with y hy
    exact Function.update_of_ne (show y ≠ 0 from hy) _ _
  have data : ∀ᶠ z in 𝓝[≠] (0:ℂ), r < ‖g z‖ ∧ ‖g z‖ < R ∧ W (g z) = z⁻¹ := by
    filter_upwards [val,hg] with z hd eq using eq.symm ▸ hd
  have c : Tendsto g (𝓝[≠] (0:ℂ)) (𝓝 (g 0)) := cont.tendsto.mono_left nhdsWithin_le_nhds
  have far : Tendsto (fun z => ‖W (g z)‖) (𝓝[≠] (0:ℂ)) atTop := by
    apply (tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))).congr'
    filter_upwards [data] with z h using congrArg norm h.2.2.symm
  have noConstant : ¬∀ᶠ z in 𝓝 (0:ℂ), g z = g 0 := by
    intro h
    have both := ((h.filter_mono nhdsWithin_le_nhds).and (far.eventually_gt_atTop ‖W (g 0)‖)).exists
    obtain ⟨z, he, hv⟩ := both
    simp [he] at hv
  have low : r ≤ ‖g 0‖ := ge_of_tendsto c.norm (data.mono fun _ h => h.1.le)
  have upper : ‖g 0‖ ≤ R := le_of_tendsto c.norm (data.mono fun _ h => h.2.1.le)
  have diff := an.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have interiorTop : ‖g 0‖ < R := by
    apply lt_of_le_of_ne upper
    intro he
    apply noConstant (eventually_eq_of_isLocalMax_norm diff ?_)
    change ∀ᶠ z in 𝓝 (0:ℂ), ‖g z‖ ≤ ‖g 0‖
    rw [← nhdsNE_sup_pure (0:ℂ), eventually_sup]
    exact ⟨data.mono fun _ h => he.symm ▸ h.2.1.le, by simp⟩
  have eqlow : ‖g 0‖ = r := by
    by_contra hne
    have cl := (cw (g 0) (lt_of_le_of_ne low (Ne.symm hne)) interiorTop).norm.tendsto.comp c
    have ev := cl.eventually (gt_mem_nhds (lt_add_one ‖W (g 0)‖))
    obtain ⟨z, hi, lo⟩ := ((far.eventually_gt_atTop (‖W (g 0)‖+1)).and ev).exists
    exact (not_lt_of_ge hi.le) lo
  have minG : IsLocalMin (norm ∘ g) 0 := by
    change ∀ᶠ z in 𝓝 (0:ℂ), ‖g 0‖ ≤ ‖g z‖
    rw [← nhdsNE_sup_pure (0:ℂ), eventually_sup]
    exact ⟨data.mono fun _ h => eqlow.symm ▸ h.1.le, by simp⟩
  have g0 := (eventually_eq_or_eq_zero_of_isLocalMin_norm diff minG).resolve_left noConstant
  have r0 : r = 0 := by simpa [g0] using eqlow.symm
  obtain ⟨ε, he, hh⟩ := Metric.mem_nhdsWithin_iff.mp data
  obtain ⟨ε', he', han⟩ := Metric.mem_nhds_iff.mp an.eventually_analyticAt
  let U := ball (0:ℂ) (min ε ε')
  have gg : InjOn g U := by
    intro z hz w hw eq
    have get {z : ℂ} (hz : z∈U) (hn : z ≠ 0) :=
      hh ⟨ball_subset_ball (min_le_left _ _) hz, hn⟩
    by_cases h1 : z = 0
    · subst z
      by_contra! h2
      have non := (get hw (Ne.symm h2)).1
      rw [← eq, g0, norm_zero] at non
      exact (not_lt_of_ge hr) non
    · by_cases h2 : w = 0
      · subst w
        have non := (get hz h1).1
        rw [eq, g0, norm_zero] at non
        exact ((not_lt_of_ge hr) non).elim
      · exact inv_inj.mp ((get hz h1).2.2.symm.trans ((congrArg W eq).trans (get hw h2).2.2))
  have dn := univalent_analytic_deriv_ne_zero (U := U) isOpen_ball
    (fun z hz => han (ball_subset_ball (min_le_right _ _) hz)) gg (mem_ball_self (lt_min he he'))
  exact ⟨r0, g, an, g0, dn, hg, data.mono fun _ h => h.2.2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_height_inverse_branch_fills_puncture
