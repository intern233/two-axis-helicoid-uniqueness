import TwoAxisHelicoid.AlmostFlatSubsectorArea

/-!
# CM I Lemma II.1.1, (II.1.3): the level length bound

`almost_flat_strip_length_bound`: for the stable strip of Lemma II.1.1 and
`2r₁ ≤ t ≤ R/3`,

`t ∫_γ k_g ≤ ℓ(t) ≤ 48 C(Cs, K₀) (m + R/r₁) t`,

the lower bound from convexity (II.1.8), the upper bound from the area bound
(II.1.19) at `R′ = 2t` and monotonicity of `ℓ`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- `∫_{R′/2}^{R′} (1 - u/R′)² du = R′/24`. -/
theorem almost_flat_profile_tail_integral {R' : ℝ} (hR : 0 < R') :
    ∫ u in (R' / 2)..R', (1 - u / R') ^ 2 = R' / 24 := by
  have deriv : ∀ u, HasDerivAt (fun u => -(R' / 3) * (1 - u / R') ^ 3) ((1 - u / R') ^ 2) u := by
    intro u
    have h := ((((hasDerivAt_id' u).div_const R').const_sub 1).fun_pow 3).const_mul (-(R' / 3))
    convert h using 1
    rw [show (3 : ℕ) - 1 = 2 from rfl]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => deriv u)
    (((continuous_const.sub (continuous_id.div_const R')).pow 2).intervalIntegrable _ _)]
  field_simp
  ring

/-- (II.1.3): `t ∫_γ k_g ≤ ℓ(t) ≤ 48 C (m + R/r₁) t` for `2r₁ ≤ t ≤ R/3`. -/
theorem almost_flat_strip_length_bound {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L R r₁ m c Cs K₀ : ℝ} (hL : 0 < L) (hr : 0 < r₁)
    (hm : 0 ≤ m) (hc : 1 / 2 ≤ c) (hCs : 0 ≤ Cs) (hK : 0 ≤ K₀)
    (potential : ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ Cs / r₁ ^ 2)
    (convex : ∀ s ∈ Icc 0 L, 0 ≤ radialPartial J (polarParameterCLM (0, s)))
    (length : almostFlatLevelLength J 0 L 0 ≤ 3 * Real.pi * m * r₁)
    (turning : almostFlatLevelCurvature J 0 L 0 ≤ K₀ * m)
    (stable : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ almostFlatStrip L R →
      0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
        (fun z => c * almostFlatPotential J z) f) :
    ∀ t ∈ Icc (2 * r₁) (R / 3),
      t * almostFlatLevelCurvature J 0 L 0 ≤ almostFlatLevelLength J 0 L t ∧
      almostFlatLevelLength J 0 L t ≤
        48 * almostFlatAreaConstant Cs K₀ * (m + R / r₁) * t := by
  intro t ht
  have tpos : 0 < t := by linarith [ht.1]
  have Rpos : 0 < R := by linarith [ht.2]
  have nonnegV : ∀ z ∈ almostFlatBox 0 R 0 L, 0 ≤ almostFlatPotential J z :=
    fun z hz => (potential z hz).1
  have k0 : 0 ≤ almostFlatLevelCurvature J 0 L 0 :=
    intervalIntegral.integral_nonneg hL.le (fun s hs => convex s hs)
  have tR : t ∈ Icc 0 R := ⟨tpos.le, by linarith [ht.2]⟩
  constructor
  · have lower := almost_flat_level_length_lower smooth positive hL.le nonnegV tR
    have := almost_flat_level_length_nonneg positive hL.le 0
    linarith
  · set R' := 2 * t with hR'
    have hR'1 : r₁ ≤ R' := by rw [hR']; linarith [ht.1]
    have hR'2 : R' < R := by rw [hR']; linarith [ht.2]
    have R'pos : 0 < R' := by rw [hR']; linarith
    have area := almost_flat_strip_area_bound smooth positive hL hr hm hc hCs hK hR'1 hR'2
      potential convex length turning stable
    have cℓ := (almost_flat_level_length_smooth smooth 0 L).continuous
    have mono := almost_flat_level_length_monotoneOn smooth positive hL.le nonnegV k0
    have ℓnn : ∀ u, 0 ≤ almostFlatLevelLength J 0 L u :=
      fun u => almost_flat_level_length_nonneg positive hL.le u
    have cO : Continuous fun u => (1 - u / R') ^ 2 * almostFlatLevelLength J 0 L u :=
      ((continuous_const.sub (continuous_id.div_const R')).pow 2).mul cℓ
    have half : R' / 2 = t := by rw [hR']; ring
    have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := t)
      (c := R') (cO.intervalIntegrable 0 t) (cO.intervalIntegrable t R')
    have head : 0 ≤ ∫ u in (0:ℝ)..t, (1 - u / R') ^ 2 * almostFlatLevelLength J 0 L u :=
      intervalIntegral.integral_nonneg tpos.le (fun u _ => mul_nonneg (sq_nonneg _) (ℓnn u))
    have tail : almostFlatLevelLength J 0 L t * (R' / 24) ≤
        ∫ u in t..R', (1 - u / R') ^ 2 * almostFlatLevelLength J 0 L u := by
      have e := almost_flat_profile_tail_integral R'pos
      rw [half] at e
      rw [← e, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (μ := volume) (by linarith) ?_ ?_ ?_
      · exact (continuous_const.mul ((continuous_const.sub
          (continuous_id.div_const R')).pow 2)).intervalIntegrable _ _
      · exact cO.intervalIntegrable _ _
      intro u hu
      have grow := mono ⟨tpos.le, by linarith [ht.2]⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu.1
      have := mul_le_mul_of_nonneg_left grow (sq_nonneg (1 - u / R'))
      linarith
    have A0 := almostFlatAreaConstant_nonneg (Cs := Cs) hK
    have key : almostFlatLevelLength J 0 L t * (R' / 24) ≤
        almostFlatAreaConstant Cs K₀ * R' ^ 2 * (m + R' / r₁) := by linarith
    have Rr : R' / r₁ ≤ R / r₁ := div_le_div_of_nonneg_right hR'2.le hr.le
    have bound : almostFlatAreaConstant Cs K₀ * R' ^ 2 * (m + R' / r₁) ≤
        almostFlatAreaConstant Cs K₀ * R' ^ 2 * (m + R / r₁) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have key2 := key.trans bound
    rw [hR'] at key2
    have e : almostFlatAreaConstant Cs K₀ * (2 * t) ^ 2 * (m + R / r₁) =
        (48 * almostFlatAreaConstant Cs K₀ * (m + R / r₁) * t) * ((2 * t) / 24) := by ring
    rw [e] at key2
    exact le_of_mul_le_mul_right key2 (by positivity)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_profile_tail_integral
#print axioms TwoAxisHelicoid.almost_flat_strip_length_bound
