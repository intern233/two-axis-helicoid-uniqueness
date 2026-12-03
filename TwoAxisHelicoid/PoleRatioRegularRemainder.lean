module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Field.Lemmas

public section
namespace TwoAxisHelicoid
open Filter Set Topology Bornology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A bounded holomorphic remainder disappears after division by the
height differential at a pole, in any original puncture coordinate. -/
theorem pole_quotient_tendsto_of_regular_remainder {f h Q : 𝕜 → 𝕜} {p c : 𝕜}
    (pole : meromorphicOrderAt h p<0) (cont : ContinuousAt Q p)
    (remainder : ∀ᶠ z in 𝓝[≠] p, f z-c*h z=Q z) :
    Tendsto (fun z => f z/h z) (𝓝[≠] p) (𝓝 c) := by
  have far := tendsto_cobounded_of_meromorphicOrderAt_neg pole
  have inv : Tendsto (fun z => (h z)⁻¹) (𝓝[≠] p) (𝓝 0) := tendsto_inv₀_cobounded.comp far
  have non := (tendsto_norm_cobounded_atTop.comp far).eventually_gt_atTop 0
  have limit : Tendsto (fun z => c+Q z*(h z)⁻¹) (𝓝[≠] p) (𝓝 c) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x:=c)).add (cont.continuousWithinAt.tendsto.mul inv)
  apply limit.congr'
  filter_upwards [non,remainder] with z large eq
  have hz : h z≠0 := norm_pos_iff.mp large
  rw [sub_eq_iff_eq_add.mp eq,add_div,mul_div_cancel_right₀ _ hz,div_eq_mul_inv,add_comm]

/-- When both differentials have the same pole order, the coefficient
in their regular difference is the quotient of their actual principal
Laurent coefficients. In particular it is nonzero and unique. -/
theorem regular_pole_coefficient_eq_laurent_ratio {f h Q : 𝕜 → 𝕜} {p c : 𝕜}
    (fm : MeromorphicAt f p) (hm : MeromorphicAt h p)
    (order : meromorphicOrderAt f p=meromorphicOrderAt h p) (pole : meromorphicOrderAt h p<0)
    (cont : ContinuousAt Q p) (remainder : ∀ᶠ z in 𝓝[≠] p, f z-c*h z=Q z) :
    c=meromorphicTrailingCoeffAt f p/meromorphicTrailingCoeffAt h p ∧ c≠0 ∧
      ∀ (k : 𝕜) (U : 𝕜 → 𝕜), ContinuousAt U p → (∀ᶠ z in 𝓝[≠] p, f z-k*h z=U z) → k=c := by
  let w (z : 𝕜) := (z-p)^(-(meromorphicOrderAt h p).untop₀)
  have lf : Tendsto (fun z => w z*f z) (𝓝[≠] p) (𝓝 (meromorphicTrailingCoeffAt f p)) := by
    have hf := fm.tendsto_nhds_meromorphicTrailingCoeffAt
    rw [order] at hf
    apply hf.congr'
    filter_upwards with z
    simp [w]
  have lh : Tendsto (fun z => w z*h z) (𝓝[≠] p) (𝓝 (meromorphicTrailingCoeffAt h p)) := by
    apply hm.tendsto_nhds_meromorphicTrailingCoeffAt.congr'
    filter_upwards with z
    simp [w]
  have finite : meromorphicOrderAt h p≠⊤ := ne_top_of_lt pole
  have hn := hm.meromorphicTrailingCoeffAt_ne_zero finite
  have fn := fm.meromorphicTrailingCoeffAt_ne_zero (order.trans_ne finite)
  have measured := pole_quotient_tendsto_of_regular_remainder pole cont remainder
  have ratio : Tendsto (fun z => f z/h z) (𝓝[≠] p) (𝓝 (meromorphicTrailingCoeffAt f p/meromorphicTrailingCoeffAt h p)) := by
    apply (lf.div lh hn).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have wn : w z≠0 := zpow_ne_zero _ (sub_ne_zero.mpr hz)
    exact mul_div_mul_left _ _ wn
  have eq := tendsto_nhds_unique measured ratio
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    exact div_ne_zero fn hn
  · intro k U cu rest
    exact tendsto_nhds_unique (pole_quotient_tendsto_of_regular_remainder pole cu rest) measured

end TwoAxisHelicoid
