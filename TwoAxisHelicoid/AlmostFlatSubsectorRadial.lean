import TwoAxisHelicoid.AlmostFlatSubsectorSideBounds

/-!
# CM I Lemma II.1.1: the radial stability inequality with the side cutoff

`almost_flat_radial_stability_bound`: on the strip `0 < t < R`, `0 < s < L`,
if `0 ≤ V ≤ 2a²`, the base curve satisfies `∂_t J ≥ 0`, and the strip is
stable with weight `c ≥ 0`, then for every radial `C¹` profile `φ` supported
in `[t₁, t₂] ⊂ (0, R)` and every `δ > 0`,

`c ∫ φ² p ≤ (1+δ) ∫ φ′² ℓ + ((1 + 1/δ) E + 4 c a² r) ∫ φ²`,

with `p(t) = ∫ V J ds`, `ℓ(t)` the level length and
`E = 4 B² (((1/t₁ + a) r)² + 1) / r` the lateral energy of the side cutoff at
scale `r`. This is CM's (II.1.13)–(II.1.15) for product tests, reduced to one
variable; all the remaining steps of Lemma II.1.1 are one-variable calculus.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- `w̃(z) = ∫_{im z}^L J(re z, σ) dσ`. -/
theorem almost_flat_side_coarclength_eq {J : ℂ → ℝ} (continuousJ : Continuous J) (L : ℝ)
    (z : ℂ) : almostFlatSideCoArclength J L z = ∫ σ in z.im..L, J (polarParameterCLM (z.re, σ)) := by
  have continuous := almost_flat_slice_continuous continuousJ z.re
  rw [almostFlatSideCoArclength, almostFlatSideArclength, almostFlatLevelLength]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := z.im)
    (continuous.intervalIntegrable _ _) (continuous.intervalIntegrable _ _)]
  ring

/-- The side cutoff is supported inside `0 < s < L`. -/
theorem almost_flat_side_cutoff_lateral {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L r : ℝ} (hr : 0 < r) :
    tsupport (almostFlatSideCutoff J L r) ⊆ {z : ℂ | 0 < z.im ∧ z.im < L} := by
  have cw := (almost_flat_side_arclength_smooth smooth).continuous
  have cv := (almost_flat_side_coarclength_smooth smooth L).continuous
  have closed : IsClosed {z : ℂ | r / 2 ≤ almostFlatSideArclength J z ∧
      r / 2 ≤ almostFlatSideCoArclength J L z} :=
    (isClosed_le continuous_const cw).inter (isClosed_le continuous_const cv)
  have sub : Function.support (almostFlatSideCutoff J L r) ⊆ {z : ℂ |
      r / 2 ≤ almostFlatSideArclength J z ∧ r / 2 ≤ almostFlatSideCoArclength J L z} := by
    intro z hz
    constructor
    · by_contra low
      apply hz
      show almostFlatSideCutoff J L r z = 0
      unfold almostFlatSideCutoff
      refine mul_eq_zero.mpr (Or.inl (almost_flat_side_profile_zero ?_))
      rw [div_le_iff₀ hr]
      linarith [not_le.mp low]
    · by_contra low
      apply hz
      show almostFlatSideCutoff J L r z = 0
      unfold almostFlatSideCutoff
      refine mul_eq_zero.mpr (Or.inr (almost_flat_side_profile_zero ?_))
      rw [div_le_iff₀ hr]
      linarith [not_le.mp low]
  intro z hz
  obtain ⟨hw, hv⟩ := closure_minimal sub closed hz
  have slice := almost_flat_slice_continuous smooth.continuous z.re
  constructor
  · by_contra nonpos
    have le : z.im ≤ 0 := not_lt.mp nonpos
    have : almostFlatSideArclength J z ≤ 0 := by
      rw [almostFlatSideArclength, intervalIntegral.integral_symm]
      have := intervalIntegral.integral_nonneg (μ := volume) le (fun σ _ => (positive (polarParameterCLM
        (z.re, σ))).le)
      linarith
    linarith
  · by_contra big
    have le : L ≤ z.im := not_lt.mp big
    have : almostFlatSideCoArclength J L z ≤ 0 := by
      rw [almost_flat_side_coarclength_eq smooth.continuous, intervalIntegral.integral_symm]
      have := intervalIntegral.integral_nonneg (μ := volume) le (fun σ _ => (positive (polarParameterCLM
        (z.re, σ))).le)
      linarith
    linarith

/-- The radial stability inequality with the side cutoff at scale `r`. -/
theorem almost_flat_radial_stability_bound {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L R a c r : ℝ} (hL : 0 < L) (ha : 0 < a) (hc : 0 ≤ c)
    (hr : 0 < r)
    (potential : ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ 2 * a ^ 2)
    (convex : ∀ σ ∈ Icc 0 L, 0 ≤ radialPartial J (polarParameterCLM (0, σ)))
    (stable : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ almostFlatStrip L R →
      0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
        (fun z => c * almostFlatPotential J z) f)
    {φ : ℝ → ℝ} (smoothφ : ContDiff ℝ 1 φ) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂ : t₂ < R) (supportφ : ∀ t, t ∉ Icc t₁ t₂ → φ t = 0) {δ : ℝ} (hδ : 0 < δ) :
    c * ∫ t in t₁..t₂, φ t ^ 2 * almostFlatLevelPotential J 0 L t ≤
      (1 + δ) * (∫ t in t₁..t₂, deriv φ t ^ 2 * almostFlatLevelLength J 0 L t) +
      ((1 + 1 / δ) * (4 * almostFlatProfileBound ^ 2 * (((1 / t₁ + a) * r) ^ 2 + 1) / r) +
        c * (2 * (2 * a ^ 2) * r)) * ∫ t in t₁..t₂, φ t ^ 2 := by
  set χ := almostFlatSideCutoff J L r with hχ
  have main := almost_flat_radial_stability smooth positive hL stable
    ((almost_flat_side_cutoff_smooth smooth L r).of_le (by simp))
    (almost_flat_side_cutoff_range J L r) (almost_flat_side_cutoff_lateral smooth positive hr)
    smoothφ h₁ h₁₂ h₂ supportφ hδ
  set E := 4 * almostFlatProfileBound ^ 2 * (((1 / t₁ + a) * r) ^ 2 + 1) / r with hE
  have continuousφ2 : Continuous fun t => φ t ^ 2 := smoothφ.continuous.pow 2
  have energyLevel : ∀ t ∈ Icc t₁ t₂, almostFlatSideEnergy J χ L t ≤ E := by
    intro t ht
    have inside : t ∈ Ioo 0 R := ⟨h₁.trans_le ht.1, ht.2.trans_lt h₂⟩
    have bound := almost_flat_side_energy_bound smooth positive hL ha hr potential convex inside
    have step : ((1 / t + a) * r) ^ 2 ≤ ((1 / t₁ + a) * r) ^ 2 := by
      have inv : 1 / t ≤ 1 / t₁ := one_div_le_one_div_of_le h₁ ht.1
      have nonneg : 0 ≤ (1 / t + a) * r := by
        have := one_div_pos.mpr inside.1
        positivity
      have le : (1 / t + a) * r ≤ (1 / t₁ + a) * r := by nlinarith
      nlinarith
    calc almostFlatSideEnergy J χ L t
        ≤ 4 * almostFlatProfileBound ^ 2 * (((1 / t + a) * r) ^ 2 + 1) / r := bound
      _ ≤ E := by
          rw [hE]
          apply div_le_div_of_nonneg_right _ hr.le
          have := almostFlatProfileBound_pos
          have : 0 ≤ 4 * almostFlatProfileBound ^ 2 := by positivity
          nlinarith
  have lossLevel : ∀ t ∈ Icc t₁ t₂, almostFlatSideLoss J χ L t ≤ 2 * (2 * a ^ 2) * r := by
    intro t ht
    exact almost_flat_side_loss_bound smooth positive hL hr potential
      ⟨h₁.trans_le ht.1, ht.2.trans_lt h₂⟩
  have dχ := (almost_flat_side_cutoff_smooth smooth L r).continuous_fderiv (n := ∞) (by simp)
  have continuousE : Continuous (almostFlatSideEnergy J χ L) :=
    almost_flat_level_integral_continuous (G := fun z => J z * fderiv ℝ χ z 1 ^ 2 +
        fderiv ℝ χ z I ^ 2 / J z)
      ((smooth.continuous.mul ((dχ.clm_apply continuous_const).pow 2)).add
        (((dχ.clm_apply continuous_const).pow 2).div smooth.continuous
          (fun z => (positive z).ne'))) 0 L
  have continuousQ : Continuous (almostFlatSideLoss J χ L) :=
    almost_flat_level_integral_continuous (G := fun z => almostFlatPotential J z * J z *
        (1 - χ z ^ 2))
      (((almost_flat_potential_smooth smooth positive).continuous.mul smooth.continuous).mul
        (continuous_const.sub ((almost_flat_side_cutoff_smooth smooth L r).continuous.pow 2))) 0 L
  have intφ2 : IntervalIntegrable (fun t => φ t ^ 2) volume t₁ t₂ :=
    continuousφ2.intervalIntegrable _ _
  have boundE : (∫ t in t₁..t₂, φ t ^ 2 * almostFlatSideEnergy J χ L t) ≤
      E * ∫ t in t₁..t₂, φ t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h₁₂ ?_ ?_ ?_
    · exact (continuousφ2.mul continuousE).intervalIntegrable _ _
    · exact (continuous_const.mul continuousφ2).intervalIntegrable _ _
    · intro t ht
      have := mul_le_mul_of_nonneg_left (energyLevel t ht) (sq_nonneg (φ t))
      linarith
  have boundQ : (∫ t in t₁..t₂, φ t ^ 2 * almostFlatSideLoss J χ L t) ≤
      (2 * (2 * a ^ 2) * r) * ∫ t in t₁..t₂, φ t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h₁₂ ?_ ?_ ?_
    · exact (continuousφ2.mul continuousQ).intervalIntegrable _ _
    · exact (continuous_const.mul continuousφ2).intervalIntegrable _ _
    · intro t ht
      have := mul_le_mul_of_nonneg_left (lossLevel t ht) (sq_nonneg (φ t))
      linarith
  have coefficient : 0 ≤ 1 + 1 / δ := by positivity
  have e1 := mul_le_mul_of_nonneg_left boundE coefficient
  have e2 := mul_le_mul_of_nonneg_left boundQ hc
  nlinarith [main, e1, e2]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_side_cutoff_lateral
#print axioms TwoAxisHelicoid.almost_flat_radial_stability_bound
