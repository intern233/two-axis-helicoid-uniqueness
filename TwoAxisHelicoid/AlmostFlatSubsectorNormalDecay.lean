import TwoAxisHelicoid.AlmostFlatSubsectorParameterDecay
import TwoAxisHelicoid.AlmostFlatSubsectorNormalRay

/-!
# CM I §II.1, steps T6 → T7 (A6/A7): the decay in linear form

The normal analysis of T7–T8 (`almost_flat_fermi_normal_oscillation`,
`almost_flat_fermi_level_turning`) takes the curvature decay in the linear form
`re z · κ(z) ≤ A`. `almost_flat_normal_decay_linear` produces it from the sector form of (II.1.29)
(`almost_flat_parameter_sector_decay`) with `A = 8 √(TC / ε₀)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set

/-- **(II.1.29), linear form.** Under the hypotheses of `almost_flat_parameter_sector_decay`,
`re z · κ(z) ≤ 8 √(TC / ε₀)`. -/
theorem almost_flat_normal_decay_linear {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {r₁ : ℝ} (hr : 0 < r₁)
    (base : ∀ s ∈ Icc 0 L,
      J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s)))
    {z : ℂ} (ht : 0 < z.re) {a b c d : ℝ} (ha : 0 ≤ a) (hat : a ≤ 3 * z.re / 4)
    (hbt : 5 * z.re / 4 ≤ b) (hb : b < R) (hc : 0 < c) (hd : d < L)
    (left : r₁ ≤ almostFlatLevelLength J c z.im 0) (right : r₁ ≤ almostFlatLevelLength J z.im d 0)
    (small : almostFlatTotalCurvature J a b c d < smallMassThreshold) :
    z.re * chartCurvatureScale X z ≤
      8 * Real.sqrt (almostFlatTotalCurvature J a b c d / smallMassThreshold) := by
  have h := almost_flat_parameter_sector_decay fermi hr base ht ha hat hbt hb hc hd left right small
  have threshold := smallMassThreshold_pos
  have κnonneg := almost_flat_normal_scale_nonneg X z
  have nonnegQ : 0 ≤ almostFlatTotalCurvature J a b c d / smallMassThreshold := by
    have lhs : 0 ≤ chartCurvatureScale X z ^ 2 * z.re ^ 2 := by positivity
    have : 0 ≤ 64 * almostFlatTotalCurvature J a b c d / smallMassThreshold := lhs.trans h
    have e : 64 * almostFlatTotalCurvature J a b c d / smallMassThreshold =
        64 * (almostFlatTotalCurvature J a b c d / smallMassThreshold) := by ring
    rw [e] at this
    linarith
  have key : (z.re * chartCurvatureScale X z) ^ 2 ≤
      (8 * Real.sqrt (almostFlatTotalCurvature J a b c d / smallMassThreshold)) ^ 2 := by
    calc (z.re * chartCurvatureScale X z) ^ 2 = chartCurvatureScale X z ^ 2 * z.re ^ 2 := by ring
      _ ≤ 64 * almostFlatTotalCurvature J a b c d / smallMassThreshold := h
      _ = (8 * Real.sqrt (almostFlatTotalCurvature J a b c d / smallMassThreshold)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt nonnegQ]
          ring
  exact (sq_le_sq₀ (mul_nonneg ht.le κnonneg) (by positivity)).mp key

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_normal_decay_linear
