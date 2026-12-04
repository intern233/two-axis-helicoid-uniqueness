import TwoAxisHelicoid.PaperHeightExteriorInverse
import TwoAxisHelicoid.PaperRegularChartLogFactor
import TwoAxisHelicoid.PaperActualGaussHalfplanePole

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology

/-- An inverse branch over the whole exterior disk, even on an a priori thick
round annulus, forces the original height to have a simple pole and its
differential to have order minus two on the resulting punctured disk. -/
theorem height_double_pole_of_round_exterior_inverse {r R : ℝ} (hr : 0 ≤ r) (W k : ℂ → ℂ)
    (cw : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < R → ContinuousAt W z)
    (hk : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ k z)
    (val : ∀ᶠ z in 𝓝[≠] (0:ℂ), r < ‖k z‖ ∧ ‖k z‖ < R ∧ W (k z) = z⁻¹) :
    r = 0 ∧ MeromorphicAt W 0 ∧ meromorphicOrderAt W 0 = ((-1:ℤ):WithTop ℤ) ∧
      MeromorphicAt (deriv W) 0 ∧ meromorphicOrderAt (deriv W) 0 = ((-2:ℤ):WithTop ℤ) := by
  obtain ⟨r0,g,ag,g0,gn,_,w⟩ := round_height_inverse_branch_fills_puncture hr W k cw hk val
  let h := ag.hasStrictDerivAt.localInverse _ _ _ gn
  have ah : AnalyticAt ℂ h 0 := by simpa only [g0] using ag.analyticAt_localInverse gn
  have left : ∀ᶠ z in 𝓝 (0:ℂ), h (g z)=z := ag.hasStrictDerivAt.eventually_left_inverse gn
  have right : ∀ᶠ z in 𝓝 (0:ℂ), g (h z)=z := by simpa [g0] using ag.hasStrictDerivAt.eventually_right_inverse gn
  have h0 : h 0 = 0 := by simpa only [g0] using left.self_of_nhds
  have hd : HasDerivAt h (deriv g 0)⁻¹ 0 := by simpa only [g0] using (ag.hasStrictDerivAt.to_localInverse gn).hasDerivAt
  have hn : deriv h 0 ≠ 0 := hd.deriv ▸ inv_ne_zero gn
  have ht : Tendsto h (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by
    simpa only [h0] using ah.differentiableAt.hasDerivAt.tendsto_nhdsNE hn
  have hgerm : (fun z => (h z)⁻¹) =ᶠ[𝓝[≠] (0:ℂ)] W := by
    filter_upwards [right.filter_mono nhdsWithin_le_nhds,ht.eventually w] with z v e
    rw [v] at e
    exact e.symm
  have mer : MeromorphicAt W 0 := ah.meromorphicAt.inv.congr hgerm
  obtain ⟨L,al,fac⟩ := regular_chart_log_factor ah h0 hn
  have ord : meromorphicOrderAt W 0 = ((-1:ℤ):WithTop ℤ) := by
    apply (meromorphicOrderAt_eq_int_iff mer).mpr
    refine ⟨fun z => exp (-L z),al.neg.cexp,exp_ne_zero _,?_⟩
    filter_upwards [hgerm,fac.filter_mono nhdsWithin_le_nhds] with z he hf
    rw [← he,hf]
    simp [sub_zero,smul_eq_mul,exp_neg,mul_comm]
  exact ⟨r0,mer,ord,mer.deriv,meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (n := (-1:ℤ)) (by norm_num) ord⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.height_double_pole_of_round_exterior_inverse
