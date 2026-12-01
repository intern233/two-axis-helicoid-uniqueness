import TwoAxisHelicoid.AlmostFlatSubsectorLogCutoff

/-!
# CM I Lemma II.1.1 on the parameter strip

`almost_flat_strip_total_curvature`: let `J : ℂ → ℝ` be smooth and positive,
and consider the strip `0 < t < R`, `0 < s < L` with metric `dt² + J² ds²`
(the parameter strip of a sector over a curve `γ = {t = 0}`, `t` = distance to
`γ`). Assume
* `0 ≤ |A|² ≤ Cs/r₁²` on the strip (`|A|² = -2K = almostFlatPotential J`);
* `∂_t J ≥ 0` on the base curve (`k_g ≥ 0`);
* `Length(γ) ≤ 3π m r₁` and `∫_γ k_g ≤ K₀ m`;
* stability with weight `c ≥ 1/2` for tests supported in the open strip.

Then, with constants depending only on `Cs` and `K₀`:
* (II.1.2) for `Ω ≥ 4` with `Ω r₁ ≤ R/(3Ω)`,
  `∫_{Ωr₁}^{R/(3Ω)} ∫ |A|² ≤ C₁ R/r₁ + C₂ (m + R/r₁)/log Ω`;
* (II.1.3) for `2r₁ ≤ t ≤ R/3`, `t ∫_γ k_g ≤ ℓ(t) ≤ C₃ (m + R/r₁) t`.

This is CM I Lemma II.1.1 with Remark II.1.32 (only `∫ k_g` is used, through
`K₀`) and ½-stability (`c ≥ 1/2`) built in. No embedding, disk topology or
auxiliary curve `γ∂` is used: everything happens on the parameter strip, and
the integrals count the sector with multiplicity.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- The constant `C₁` of (II.1.2). -/
def almostFlatSideConstant (Cs : ℝ) : ℝ :=
  40 / 3 * almostFlatProfileBound ^ 2 * ((1 / 2 + almostFlatShift Cs) ^ 2 + 1) +
    4 / 3 * almostFlatShift Cs ^ 2

/-- The constant `C₂` of (II.1.2). -/
def almostFlatLogConstant (Cs K₀ : ℝ) : ℝ :=
  120 * almostFlatAreaConstant Cs K₀ * almostFlatProfileBound ^ 2

/-- The constant `C₃` of (II.1.3). -/
def almostFlatLengthConstant (Cs K₀ : ℝ) : ℝ := 48 * almostFlatAreaConstant Cs K₀

private theorem almost_flat_log_absorption {c T X Y Z : ℝ} (hc : 1 / 2 ≤ c) (X0 : 0 ≤ X)
    (Y0 : 0 ≤ Y) (h : c * T ≤ X + Y + c * Z) : T ≤ 2 * X + 2 * Y + Z := by
  have cpos : 0 < c := by linarith
  have h1 : c * (T - Z) ≤ X + Y := by linarith
  have h2 : X + Y ≤ c * (2 * (X + Y)) := by nlinarith
  have h3 : c * (T - Z) ≤ c * (2 * (X + Y)) := h1.trans h2
  have := le_of_mul_le_mul_left h3 cpos
  linarith

set_option maxHeartbeats 1000000 in
/-- (II.1.2): the total curvature of the middle of the strip. -/
theorem almost_flat_strip_log_total_curvature {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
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
        (fun z => c * almostFlatPotential J z) f)
    {Ω : ℝ} (hΩ : 4 ≤ Ω) (plateau : Ω * r₁ ≤ R / (3 * Ω)) :
    almostFlatTotalCurvature J (Ω * r₁) (R / (3 * Ω)) 0 L ≤
      almostFlatSideConstant Cs * (R / r₁) +
        almostFlatLogConstant Cs K₀ * (m + R / r₁) / Real.log Ω := by
  set σ := almostFlatShift Cs with hσ
  have σ1 : 1 ≤ σ := almostFlatShift_ge_one Cs
  have σpos : 0 < σ := by linarith
  set a := σ / r₁ with ha
  have apos : 0 < a := div_pos σpos hr
  have Ωpos : 0 < Ω := by linarith
  have Ω1 : 1 < Ω := by linarith
  have logΩ : 0 < Real.log Ω := Real.log_pos Ω1
  set q := Real.sqrt Ω with hq
  have q2 : 2 ≤ q := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hq, ← h4]
    exact Real.sqrt_le_sqrt hΩ
  have qpos : 0 < q := by linarith
  have qq : q * q = Ω := Real.mul_self_sqrt Ωpos.le
  have qΩ : q ≤ Ω := by nlinarith
  have Rpos : 0 < R := by
    have : 0 < Ω * r₁ := mul_pos Ωpos hr
    have := this.trans_le plateau
    rwa [div_pos_iff_of_pos_right (by positivity)] at this
  have plateau' : r₁ * Ω ≤ R / 3 / Ω := by
    have e : R / (3 * Ω) = R / 3 / Ω := by field_simp
    rw [← e]
    linarith
  set t₁ := r₁ * q with ht₁
  set t₂ := R / 3 / q with ht₂
  have t₁pos : 0 < t₁ := mul_pos hr qpos
  have t₁Ω : t₁ ≤ r₁ * Ω := mul_le_mul_of_nonneg_left qΩ hr.le
  have Ωt₂ : R / 3 / Ω ≤ t₂ := div_le_div_of_nonneg_left (by positivity) qpos qΩ
  have t₁₂ : t₁ ≤ t₂ := (t₁Ω.trans plateau').trans Ωt₂
  have t₂R : t₂ < R := by
    have : t₂ ≤ R / 3 := by
      rw [ht₂, div_le_iff₀ qpos]
      nlinarith
    linarith
  have t₁2 : 2 * r₁ ≤ t₁ := by rw [ht₁]; nlinarith
  have t₂3 : t₂ ≤ R / 3 := by
    rw [ht₂, div_le_iff₀ qpos]
    nlinarith
  -- strip hypotheses in Riccati form
  have pot2 : ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ 2 * a ^ 2 := by
    intro z hz
    obtain ⟨v0, v1⟩ := potential z hz
    refine ⟨v0, v1.trans ?_⟩
    have hs := Real.sq_sqrt hCs
    have s0 := Real.sqrt_nonneg Cs
    have bound : Cs ≤ 2 * σ ^ 2 := by rw [hσ, almostFlatShift]; nlinarith
    rw [ha, div_pow]
    calc Cs / r₁ ^ 2 ≤ 2 * σ ^ 2 / r₁ ^ 2 := div_le_div_of_nonneg_right bound (by positivity)
      _ = 2 * (σ ^ 2 / r₁ ^ 2) := by ring
  have nonnegV : ∀ z ∈ almostFlatBox 0 R 0 L, 0 ≤ almostFlatPotential J z :=
    fun z hz => (potential z hz).1
  -- the radial inequality for the logarithmic cutoff
  set ψ := almostFlatLogCutoff r₁ (R / 3) Ω with hψ
  have radial := almost_flat_radial_stability_bound smooth positive hL apos (by linarith) hr pot2
    convex stable ((almost_flat_log_cutoff_smooth hr (by positivity)).of_le (by simp)) t₁pos t₁₂
    t₂R (almost_flat_log_cutoff_support hr (by positivity) Ω1) (by norm_num : (0:ℝ) < 1 / 4)
  -- (II.1.3) on the support
  set C := 48 * almostFlatAreaConstant Cs K₀ * (m + R / r₁) with hC
  have A0 := almostFlatAreaConstant_nonneg (Cs := Cs) hK
  have C0 : 0 ≤ C := by rw [hC]; have := div_nonneg Rpos.le hr.le; positivity
  have lengthBound := almost_flat_strip_length_bound smooth positive hL hr hm hc hCs hK potential
    convex length turning stable
  have cℓ := (almost_flat_level_length_smooth smooth 0 L).continuous
  have energy := almost_flat_log_cutoff_energy (C := C) cℓ hr (by positivity) Ω1 plateau' C0
    (fun t _ => almost_flat_level_length_nonneg positive hL.le t)
    (fun t ht => (lengthBound t ⟨t₁2.trans ht.1, ht.2.trans t₂3⟩).2)
  -- the mass and the lower bound
  have cψ := (almost_flat_log_cutoff_smooth (Ω := Ω) hr (by positivity : (0:ℝ) < R / 3)).continuous
  have mass : (∫ t in t₁..t₂, ψ t ^ 2) ≤ R / 3 := by
    have bound : ∀ t ∈ Icc t₁ t₂, ψ t ^ 2 ≤ 1 := by
      intro t _
      obtain ⟨p0, p1⟩ := almost_flat_log_cutoff_range r₁ (R / 3) Ω t
      nlinarith
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => ψ t ^ 2) t₁₂
      ((cψ.pow 2).intervalIntegrable _ _) intervalIntegrable_const bound
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    linarith
  have cp : Continuous (almostFlatLevelPotential J 0 L) :=
    almost_flat_level_potential_continuous smooth positive 0 L
  have pnn : ∀ t ∈ Ioo 0 R, 0 ≤ almostFlatLevelPotential J 0 L t := fun t ht =>
    almost_flat_level_potential_nonneg smooth positive hL.le nonnegV ht
  have cψp : Continuous fun t => ψ t ^ 2 * almostFlatLevelPotential J 0 L t := (cψ.pow 2).mul cp
  have lower : almostFlatTotalCurvature J (Ω * r₁) (R / (3 * Ω)) 0 L ≤
      ∫ t in t₁..t₂, ψ t ^ 2 * almostFlatLevelPotential J 0 L t := by
    have e1 : Ω * r₁ = r₁ * Ω := by ring
    have e2 : R / (3 * Ω) = R / 3 / Ω := by field_simp
    rw [e1, e2]
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := r₁ * Ω)
      (cψp.intervalIntegrable _ _) (cψp.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := r₁ * Ω)
      (b := R / 3 / Ω) (cψp.intervalIntegrable _ _) (cψp.intervalIntegrable _ _)]
    have head : 0 ≤ ∫ t in t₁..(r₁ * Ω), ψ t ^ 2 * almostFlatLevelPotential J 0 L t :=
      almost_flat_integral_nonneg_Ioo t₁Ω (cψp.intervalIntegrable _ _) (fun t ht =>
        mul_nonneg (sq_nonneg _) (pnn t ⟨t₁pos.trans ht.1, by linarith [ht.2]⟩))
    have tail : 0 ≤ ∫ t in (R / 3 / Ω)..t₂, ψ t ^ 2 * almostFlatLevelPotential J 0 L t :=
      almost_flat_integral_nonneg_Ioo Ωt₂ (cψp.intervalIntegrable _ _) (fun t ht =>
        mul_nonneg (sq_nonneg _) (pnn t ⟨by linarith [ht.1, mul_pos hr Ωpos], by linarith [ht.2]⟩))
    have middle : (∫ t in (r₁ * Ω)..(R / 3 / Ω), ψ t ^ 2 * almostFlatLevelPotential J 0 L t) =
        almostFlatTotalCurvature J (r₁ * Ω) (R / 3 / Ω) 0 L := by
      unfold almostFlatTotalCurvature
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le plateau'] at ht
      simp only
      rw [hψ, almost_flat_log_cutoff_one hr Ω1 ht]
      simp [almostFlatLevelPotential]
    linarith
  -- the coefficient of the mass term
  have E : 4 * almostFlatProfileBound ^ 2 * (((1 / t₁ + a) * r₁) ^ 2 + 1) / r₁ ≤
      4 * almostFlatProfileBound ^ 2 * ((1 / 2 + σ) ^ 2 + 1) / r₁ := by
    have value : (1 / t₁ + a) * r₁ = 1 / q + σ := by
      rw [ht₁, ha]
      field_simp
    have small : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) q2
    have nonneg : 0 ≤ 1 / q + σ := by positivity
    rw [value]
    apply div_le_div_of_nonneg_right _ hr.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (1 / q + σ) ^ 2 ≤ (1 / 2 + σ) ^ 2 := by nlinarith
    linarith
  -- assemble
  have B0 := almostFlatProfileBound_pos
  have chain : c * almostFlatTotalCurvature J (Ω * r₁) (R / (3 * Ω)) 0 L ≤
      5 / 4 * (almostFlatProfileBound ^ 2 * C / Real.log Ω) +
        5 * (4 * almostFlatProfileBound ^ 2 * ((1 / 2 + σ) ^ 2 + 1) / r₁) * (R / 3) +
        c * (2 * (2 * a ^ 2) * r₁ * (R / 3)) := by
    have one4 : (1 : ℝ) + 1 / (1 / 4) = 5 := by norm_num
    rw [one4] at radial
    have hcpos : 0 ≤ c := by linarith
    have m1 := mul_le_mul_of_nonneg_left lower hcpos
    have m2 := mul_le_mul_of_nonneg_left energy (by norm_num : (0:ℝ) ≤ 1 + 1 / 4)
    have coefficient : 0 ≤ 5 * (4 * almostFlatProfileBound ^ 2 * (((1 / t₁ + a) * r₁) ^ 2 + 1) / r₁) +
        c * (2 * (2 * a ^ 2) * r₁) := by positivity
    have m3 := mul_le_mul_of_nonneg_left mass coefficient
    have m4 : 5 * (4 * almostFlatProfileBound ^ 2 * (((1 / t₁ + a) * r₁) ^ 2 + 1) / r₁) * (R / 3) ≤
        5 * (4 * almostFlatProfileBound ^ 2 * ((1 / 2 + σ) ^ 2 + 1) / r₁) * (R / 3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have expand : (5 * (4 * almostFlatProfileBound ^ 2 * (((1 / t₁ + a) * r₁) ^ 2 + 1) / r₁) +
        c * (2 * (2 * a ^ 2) * r₁)) * (R / 3) =
        5 * (4 * almostFlatProfileBound ^ 2 * (((1 / t₁ + a) * r₁) ^ 2 + 1) / r₁) * (R / 3) +
          c * (2 * (2 * a ^ 2) * r₁ * (R / 3)) := by ring
    rw [expand] at m3
    linarith [radial, m1, m2, m3, m4]
  have X0 : 0 ≤ 5 / 4 * (almostFlatProfileBound ^ 2 * C / Real.log Ω) := by positivity
  have Y0 : 0 ≤ 5 * (4 * almostFlatProfileBound ^ 2 * ((1 / 2 + σ) ^ 2 + 1) / r₁) * (R / 3) := by
    positivity
  have absorbed := almost_flat_log_absorption hc X0 Y0 chain
  have final : 2 * (5 / 4 * (almostFlatProfileBound ^ 2 * C / Real.log Ω)) +
      2 * (5 * (4 * almostFlatProfileBound ^ 2 * ((1 / 2 + σ) ^ 2 + 1) / r₁) * (R / 3)) +
      2 * (2 * a ^ 2) * r₁ * (R / 3) =
      almostFlatSideConstant Cs * (R / r₁) +
        almostFlatLogConstant Cs K₀ * (m + R / r₁) / Real.log Ω := by
    rw [almostFlatSideConstant, almostFlatLogConstant, ← hσ, hC, ha]
    field_simp
    ring
  linarith

/-- CM I Lemma II.1.1 on the parameter strip: (II.1.2) and (II.1.3). -/
theorem almost_flat_strip_total_curvature {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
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
    (∀ Ω : ℝ, 4 ≤ Ω → Ω * r₁ ≤ R / (3 * Ω) →
      almostFlatTotalCurvature J (Ω * r₁) (R / (3 * Ω)) 0 L ≤
        almostFlatSideConstant Cs * (R / r₁) +
          almostFlatLogConstant Cs K₀ * (m + R / r₁) / Real.log Ω) ∧
    ∀ t ∈ Icc (2 * r₁) (R / 3),
      t * almostFlatLevelCurvature J 0 L 0 ≤ almostFlatLevelLength J 0 L t ∧
      almostFlatLevelLength J 0 L t ≤ almostFlatLengthConstant Cs K₀ * (m + R / r₁) * t :=
  ⟨fun _ hΩ plateau => almost_flat_strip_log_total_curvature smooth positive hL hr hm hc hCs hK
      potential convex length turning stable hΩ plateau,
    fun t ht => almost_flat_strip_length_bound smooth positive hL hr hm hc hCs hK potential
      convex length turning stable t ht⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_strip_log_total_curvature
#print axioms TwoAxisHelicoid.almost_flat_strip_total_curvature
