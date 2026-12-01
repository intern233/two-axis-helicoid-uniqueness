import TwoAxisHelicoid.HolomorphicDiskNormalFamily

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology

/-- Bounded holomorphic families have a simultaneous local limit of
their values and their actual complex derivatives. The filter is an
ultrafilter so the compactness choice is explicit. -/
theorem bounded_holomorphic_family_derivative_limit {ι : Type*} (l : Ultrafilter ι)
    (F : ι → ℂ → ℂ) {U : Set ℂ} (openU : IsOpen U) {B : ℝ} (Bp : 0 < B)
    (holomorphic : ∀ i, DifferentiableOn ℂ (F i) U)
    (bounded : ∀ i z, z ∈ U → ‖F i z‖ ≤ B) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ (∀ z ∈ U, ‖f z‖ ≤ B) ∧
      TendstoLocallyUniformlyOn F f (l : Filter ι) U ∧
      TendstoLocallyUniformlyOn (fun i => deriv (F i)) (deriv f) (l : Filter ι) U := by
  let Q := fun i z => F i z/(B : ℂ)
  have localBound (z : ℂ) (hz : z ∈ U) : ∃ r : ℝ, 0 < r ∧ ball z r ⊆ U ∧
      ∀ᶠ i in (l : Filter ι), DifferentiableOn ℂ (Q i) (ball z r) ∧
        MapsTo (Q i) (ball z r) (closedBall 0 1) := by
    obtain ⟨r, rp, sub⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds hz)
    refine ⟨r, rp, sub, Eventually.of_forall fun i => ⟨(holomorphic i).div_const _ |>.mono sub, ?_⟩⟩
    intro w hw
    apply mem_closedBall_zero_iff.mpr
    change ‖F i w/(B : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Bp]
    exact (div_le_one Bp).mpr (bounded i w (sub hw))
  obtain ⟨q, convergence, analytic, bound⟩ := bounded_holomorphic_disk_normal_limit l Q localBound
  let L : ℂ →L[ℂ] ℂ := (1 : ℂ →L[ℂ] ℂ).smulRight (B : ℂ)
  let f := L ∘ q
  have conv : TendstoLocallyUniformlyOn F f (l : Filter ι) U := by
    have h := L.uniformContinuous.comp_tendstoLocallyUniformlyOn convergence
    have equal : (fun i => L ∘ Q i) = F := by
      funext i z
      change (F i z/(B : ℂ))*(B : ℂ) = F i z
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr Bp.ne')
    rwa [equal] at h
  refine ⟨f, fun z hz => (L.analyticAt _).comp (analytic z hz), ?_, conv,
    conv.deriv (Eventually.of_forall holomorphic) openU⟩
  intro z hz
  have h := mem_closedBall_zero_iff.mp (bound hz)
  change ‖q z*(B : ℂ)‖ ≤ B
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Bp]
  exact (mul_le_mul_of_nonneg_right h Bp.le).trans_eq (one_mul B)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.bounded_holomorphic_family_derivative_limit
