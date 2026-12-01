import TwoAxisHelicoid.AlmostFlatSubsectorAreaProfile

/-!
# CM I Lemma II.1.1, (II.1.19) and (II.1.3): the area and length bounds

`almost_flat_strip_area_bound` (II.1.19): for the stable strip of Lemma II.1.1
(`0 ≤ |A|² ≤ Cs/r₁²`, `∂_t J ≥ 0` on the base, `ℓ(0) ≤ 3π m r₁`,
`∫ k_g ≤ K₀ m`, weight `c ≥ 1/2`) and every `r₁ ≤ R′ < R`,

`∫₀^{R′} (1 - t/R′)² ℓ(t) dt ≤ C(Cs, K₀) R′² (m + R′/r₁)`.

`almost_flat_strip_length_bound` (II.1.3): `t ∫_γ k_g ≤ ℓ(t) ≤ 48 C (m + R/r₁) t`
for `2r₁ ≤ t ≤ R/3`.

The proof is CM's: the stability inequality with `φ = P(t/ρ)(1 - t/R′)₊²`
(`ρ = r₁/(1 + √Cs)`), two integrations by parts of `ℓ″ = p/2`, and absorption,
which works for every `c ≥ 1/2` because `24c - 5 ≥ 14c`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- `σ = 1 + √Cs`; the inner scale is `r₁/σ` and the Riccati constant `σ/r₁`. -/
def almostFlatShift (Cs : ℝ) : ℝ := 1 + Real.sqrt Cs

/-- The constant of (II.1.19). -/
def almostFlatAreaConstant (Cs K₀ : ℝ) : ℝ :=
  ((6 * K₀ + 24 * Real.pi + 12 * Real.pi * almostFlatShift Cs) +
      5 / 2 * (almostFlatProfileBound ^ 2 + 4) *
        (6 * Real.pi * almostFlatShift Cs + 2 * K₀) +
      4 * almostFlatShift Cs ^ 2 +
      40 * almostFlatProfileBound ^ 2 * (9 * almostFlatShift Cs ^ 2 + 1)) / 14

theorem almostFlatShift_ge_one (Cs : ℝ) : 1 ≤ almostFlatShift Cs := by
  have := Real.sqrt_nonneg Cs
  rw [almostFlatShift]
  linarith

theorem almostFlatAreaConstant_nonneg {Cs K₀ : ℝ} (hK : 0 ≤ K₀) :
    0 ≤ almostFlatAreaConstant Cs K₀ := by
  have σ1 := almostFlatShift_ge_one Cs
  rw [almostFlatAreaConstant]
  have := Real.pi_pos
  positivity

/-- The absorption step of (II.1.19), as pure real arithmetic. -/
private theorem almost_flat_area_absorption {c Y R' P4 Pφ Eφ Mφ TC k₀ ℓ₀ G E a2 r : ℝ}
    (hc : 1 / 2 ≤ c) (hR : 0 < R') (Y0 : 0 ≤ Y) (G0 : 0 ≤ G) (E0 : 0 ≤ E) (a20 : 0 ≤ a2)
    (r0 : 0 ≤ r)
    (radial : c * Pφ ≤ (1 + 1 / 4) * Eφ + ((1 + 1 / (1 / 4)) * E + c * (2 * (2 * a2) * r)) * Mφ)
    (energy : Eφ ≤ 4 / R' ^ 2 * Y + G) (mass : Mφ ≤ R') (pot : P4 ≤ Pφ + TC)
    (parts : 1 / 2 * P4 = -k₀ - 4 * ℓ₀ / R' + 12 / R' ^ 2 * Y) :
    14 * (Y / R' ^ 2) ≤ (2 * k₀ + 8 * (ℓ₀ / R') + TC + 2 * (2 * a2) * r * R') +
      2 * (5 / 4 * G + 5 * E * R') := by
  have cpos : 0 < c := by linarith
  set u := Y / R' ^ 2 with hu
  have u0 : 0 ≤ u := div_nonneg Y0 (by positivity)
  have e4 : 4 / R' ^ 2 * Y = 4 * u := by rw [hu]; ring
  have e12 : 12 / R' ^ 2 * Y = 12 * u := by rw [hu]; ring
  have eℓ : 4 * ℓ₀ / R' = 4 * (ℓ₀ / R') := by ring
  rw [e4] at energy
  rw [e12, eℓ] at parts
  norm_num at radial
  have hP4 : P4 = 2 * (-k₀ - 4 * (ℓ₀ / R') + 12 * u) := by linarith
  have h1 : c * P4 ≤ c * Pφ + c * TC := by
    have := mul_le_mul_of_nonneg_left pot cpos.le
    linarith
  rw [hP4] at h1
  have coef : 0 ≤ 5 * E + c * (2 * (2 * a2) * r) := by positivity
  have h2 := mul_le_mul_of_nonneg_left mass coef
  have h5 : 5 * u ≤ 10 * (c * u) := by nlinarith
  have key : 14 * (c * u) ≤ c * (2 * k₀ + 8 * (ℓ₀ / R') + TC + 2 * (2 * a2) * r * R') +
      (5 / 4 * G + 5 * E * R') := by
    nlinarith [h1, radial, h2, energy, h5]
  have Z0 : 0 ≤ 5 / 4 * G + 5 * E * R' := by positivity
  have hZ : 5 / 4 * G + 5 * E * R' ≤ 2 * c * (5 / 4 * G + 5 * E * R') := by nlinarith
  have scaled : c * (14 * u) ≤ c * ((2 * k₀ + 8 * (ℓ₀ / R') + TC + 2 * (2 * a2) * r * R') +
      2 * (5 / 4 * G + 5 * E * R')) := by nlinarith
  exact le_of_mul_le_mul_left scaled cpos

set_option maxHeartbeats 1000000 in
/-- (II.1.19). -/
theorem almost_flat_strip_area_bound {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L R r₁ m c Cs K₀ R' : ℝ} (hL : 0 < L) (hr : 0 < r₁)
    (hm : 0 ≤ m) (hc : 1 / 2 ≤ c) (hCs : 0 ≤ Cs) (hK : 0 ≤ K₀) (hR' : r₁ ≤ R') (hR'R : R' < R)
    (potential : ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ Cs / r₁ ^ 2)
    (convex : ∀ s ∈ Icc 0 L, 0 ≤ radialPartial J (polarParameterCLM (0, s)))
    (length : almostFlatLevelLength J 0 L 0 ≤ 3 * Real.pi * m * r₁)
    (turning : almostFlatLevelCurvature J 0 L 0 ≤ K₀ * m)
    (stable : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ almostFlatStrip L R →
      0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
        (fun z => c * almostFlatPotential J z) f) :
    ∫ t in (0:ℝ)..R', (1 - t / R') ^ 2 * almostFlatLevelLength J 0 L t ≤
      almostFlatAreaConstant Cs K₀ * R' ^ 2 * (m + R' / r₁) := by
  set σ := almostFlatShift Cs with hσ
  have σ1 : 1 ≤ σ := almostFlatShift_ge_one Cs
  have σpos : 0 < σ := by linarith
  set a := σ / r₁ with ha
  set ρ := r₁ / σ with hρ
  have apos : 0 < a := div_pos σpos hr
  have ρpos : 0 < ρ := div_pos hr σpos
  have aρ : a * ρ = 1 := by rw [ha, hρ]; field_simp
  have ar : a * r₁ = σ := by rw [ha]; field_simp
  have ρr : ρ ≤ r₁ := div_le_self hr.le σ1
  have ρR' : ρ ≤ R' := ρr.trans hR'
  have R'pos : 0 < R' := hr.trans_le hR'
  have cpos : 0 < c := by linarith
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
  have k0 : 0 ≤ almostFlatLevelCurvature J 0 L 0 :=
    intervalIntegral.integral_nonneg hL.le (fun s hs => convex s hs)
  have nonnegV : ∀ z ∈ almostFlatBox 0 R 0 L, 0 ≤ almostFlatPotential J z :=
    fun z hz => (potential z hz).1
  have boxρ : ∀ z ∈ almostFlatBox 0 ρ 0 L,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ 2 * a ^ 2 := fun z hz =>
    pot2 z ⟨hz.1, hz.2.1.trans_le (ρR'.trans hR'R.le), hz.2.2.1, hz.2.2.2⟩
  have shortℓ := almost_flat_level_length_short smooth positive hL.le ρpos.le apos.le aρ.le
    boxρ k0
  have shortTC := almost_flat_total_curvature_short smooth positive hL.le ρpos.le boxρ k0
  -- the radial inequality for `φ = P(t/ρ)(1 - t/R′)₊²`
  have radial := almost_flat_radial_stability_bound smooth positive hL apos cpos.le hr pot2
    convex stable (almost_flat_area_profile_c1 ρ R') (half_pos ρpos) (by linarith) hR'R
    (almost_flat_area_profile_support ρpos R'pos) (by norm_num : (0:ℝ) < 1 / 4)
  -- the comparison integrals
  have monoℓ := (almost_flat_level_length_monotoneOn smooth positive hL.le nonnegV k0).mono
    (Icc_subset_Icc le_rfl hR'R.le)
  have ℓnn : ∀ t ∈ Icc 0 R', 0 ≤ almostFlatLevelLength J 0 L t :=
    fun t _ => almost_flat_level_length_nonneg positive hL.le t
  have cℓ := (almost_flat_level_length_smooth smooth 0 L).continuous
  have energy := almost_flat_area_profile_energy cℓ ρpos ρR' monoℓ ℓnn
  have cp : Continuous (almostFlatLevelPotential J 0 L) :=
    almost_flat_level_potential_continuous smooth positive 0 L
  have pnn : ∀ t ∈ Ioo 0 R', 0 ≤ almostFlatLevelPotential J 0 L t := fun t ht =>
    almost_flat_level_potential_nonneg smooth positive hL.le nonnegV ⟨ht.1, ht.2.trans hR'R⟩
  have pot := almost_flat_area_profile_potential cp ρpos ρR' pnn
  have mass : (∫ t in (ρ / 2)..R', almostFlatAreaProfile ρ R' t ^ 2) ≤ R' := by
    have cφ := (almost_flat_area_profile_c1 ρ R').continuous
    have bound : ∀ t ∈ Icc (ρ / 2) R', almostFlatAreaProfile ρ R' t ^ 2 ≤ 1 := by
      intro t ht
      obtain ⟨p0, p1⟩ := almost_flat_area_profile_range (ρ := ρ) R'pos
        ⟨by linarith [ht.1], ht.2⟩
      nlinarith
    have := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun t => almostFlatAreaProfile ρ R' t ^ 2) (by linarith)
      ((cφ.pow 2).intervalIntegrable _ _) intervalIntegrable_const bound
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    linarith
  have parts := almost_flat_parts_twice R'pos
    (fun t => almost_flat_level_length_hasDerivAt smooth 0 L t)
    (fun t => almost_flat_level_curvature_hasDerivAt smooth positive 0 L t)
    (continuous_const.mul cp)
  have half : (∫ t in (0:ℝ)..R', (1 - t / R') ^ 4 *
      ((1 / 2) * ∫ s in (0:ℝ)..L, almostFlatPotential J (polarParameterCLM (t, s)) *
        J (polarParameterCLM (t, s)))) =
      (1 / 2) * ∫ t in (0:ℝ)..R', (1 - t / R') ^ 4 * almostFlatLevelPotential J 0 L t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [almostFlatLevelPotential]
    ring
  rw [half] at parts
  have potEq : (∫ t in (0:ℝ)..ρ, almostFlatLevelPotential J 0 L t) =
      almostFlatTotalCurvature J 0 ρ 0 L := rfl
  rw [potEq] at pot
  have Ecoef : 4 * almostFlatProfileBound ^ 2 * (((1 / (ρ / 2) + a) * r₁) ^ 2 + 1) / r₁ =
      4 * almostFlatProfileBound ^ 2 * (9 * σ ^ 2 + 1) / r₁ := by
    have : (1 / (ρ / 2) + a) * r₁ = 3 * σ := by
      rw [hρ, ha]
      field_simp
      ring
    rw [this]
    ring
  rw [Ecoef] at radial
  have Y0 : 0 ≤ ∫ t in (0:ℝ)..R', (1 - t / R') ^ 2 * almostFlatLevelLength J 0 L t :=
    intervalIntegral.integral_nonneg R'pos.le (fun t ht => mul_nonneg (sq_nonneg _) (ℓnn t ht))
  have ℓρ0 : 0 ≤ almostFlatLevelLength J 0 L ρ := almost_flat_level_length_nonneg positive hL.le ρ
  have B0 : 0 < almostFlatProfileBound := almostFlatProfileBound_pos
  have absorbed := almost_flat_area_absorption hc R'pos Y0
    (by positivity : 0 ≤ (almostFlatProfileBound ^ 2 + 4) / ρ * almostFlatLevelLength J 0 L ρ)
    (by positivity : 0 ≤ 4 * almostFlatProfileBound ^ 2 * (9 * σ ^ 2 + 1) / r₁)
    (sq_nonneg a) hr.le radial energy mass pot parts
  -- the individual bounds
  have hk : almostFlatLevelCurvature J 0 L 0 ≤ K₀ * m := turning
  have hℓR : almostFlatLevelLength J 0 L 0 / R' ≤ 3 * Real.pi * m := by
    rw [div_le_iff₀ R'pos]
    have : 3 * Real.pi * m * r₁ ≤ 3 * Real.pi * m * R' :=
      mul_le_mul_of_nonneg_left hR' (by have := Real.pi_pos; positivity)
    linarith
  have aℓ₀ : a * almostFlatLevelLength J 0 L 0 ≤ 3 * Real.pi * σ * m := by
    calc a * almostFlatLevelLength J 0 L 0 ≤ a * (3 * Real.pi * m * r₁) :=
          mul_le_mul_of_nonneg_left length apos.le
      _ = 3 * Real.pi * m * (a * r₁) := by ring
      _ = 3 * Real.pi * σ * m := by rw [ar]; ring
  have hTC : almostFlatTotalCurvature J 0 ρ 0 L ≤ 12 * Real.pi * σ * m + 4 * K₀ * m := by
    have aaρ : a ^ 2 * ρ = a := by rw [pow_two, mul_assoc, aρ, mul_one]
    have step : almostFlatTotalCurvature J 0 ρ 0 L ≤ 2 * a * almostFlatLevelLength J 0 L ρ := by
      have e : 2 * a ^ 2 * ρ * almostFlatLevelLength J 0 L ρ =
          2 * a * almostFlatLevelLength J 0 L ρ := by
        rw [show 2 * a ^ 2 * ρ * almostFlatLevelLength J 0 L ρ =
          2 * (a ^ 2 * ρ) * almostFlatLevelLength J 0 L ρ by ring, aaρ]
      linarith
    have step2 := mul_le_mul_of_nonneg_left shortℓ (by positivity : (0:ℝ) ≤ 2 * a)
    have e2 : 2 * a * (2 * (almostFlatLevelLength J 0 L 0 + ρ * almostFlatLevelCurvature J 0 L 0)) =
        4 * (a * almostFlatLevelLength J 0 L 0) + 4 * (a * ρ) * almostFlatLevelCurvature J 0 L 0 := by
      ring
    rw [e2, aρ] at step2
    linarith
  have a2r : a ^ 2 * r₁ = σ ^ 2 / r₁ := by rw [ha]; field_simp
  have h4 : 2 * (2 * a ^ 2) * r₁ * R' = 4 * σ ^ 2 * (R' / r₁) := by
    rw [show 2 * (2 * a ^ 2) * r₁ * R' = 4 * (a ^ 2 * r₁) * R' by ring, a2r]
    ring
  have hℓρ' : almostFlatLevelLength J 0 L ρ / ρ ≤ 6 * Real.pi * σ * m + 2 * K₀ * m := by
    rw [div_le_iff₀ ρpos]
    have rσ : r₁ = σ * ρ := by rw [hρ]; field_simp
    have first : 2 * almostFlatLevelLength J 0 L 0 ≤ 6 * Real.pi * σ * m * ρ := by
      have : 2 * (3 * Real.pi * m * r₁) = 6 * Real.pi * σ * m * ρ := by rw [rσ]; ring
      linarith
    have second : 2 * (ρ * almostFlatLevelCurvature J 0 L 0) ≤ 2 * K₀ * m * ρ := by
      have := mul_le_mul_of_nonneg_left hk ρpos.le
      linarith
    have : 2 * (almostFlatLevelLength J 0 L 0 + ρ * almostFlatLevelCurvature J 0 L 0) ≤
        (6 * Real.pi * σ * m + 2 * K₀ * m) * ρ := by linarith
    linarith
  have hG : (almostFlatProfileBound ^ 2 + 4) / ρ * almostFlatLevelLength J 0 L ρ ≤
      (almostFlatProfileBound ^ 2 + 4) * (6 * Real.pi * σ * m + 2 * K₀ * m) := by
    have e : (almostFlatProfileBound ^ 2 + 4) / ρ * almostFlatLevelLength J 0 L ρ =
        (almostFlatProfileBound ^ 2 + 4) * (almostFlatLevelLength J 0 L ρ / ρ) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hℓρ' (by positivity)
  have hE : 5 * (4 * almostFlatProfileBound ^ 2 * (9 * σ ^ 2 + 1) / r₁) * R' =
      20 * almostFlatProfileBound ^ 2 * (9 * σ ^ 2 + 1) * (R' / r₁) := by ring
  rw [h4, hE] at absorbed
  have Rr : 0 ≤ R' / r₁ := div_nonneg R'pos.le hr.le
  have pi0 := Real.pi_pos
  set B := almostFlatProfileBound with hB
  set G := (B ^ 2 + 4) / ρ * almostFlatLevelLength J 0 L ρ with hGdef
  have t1 : 2 * almostFlatLevelCurvature J 0 L 0 ≤ 2 * (K₀ * m) := by linarith
  have t2 : 8 * (almostFlatLevelLength J 0 L 0 / R') ≤ 8 * (3 * Real.pi * m) := by linarith
  have t4 : 2 * (5 / 4 * G) ≤ 2 * (5 / 4 * ((B ^ 2 + 4) * (6 * Real.pi * σ * m + 2 * K₀ * m))) := by
    linarith
  have step : (2 * almostFlatLevelCurvature J 0 L 0 + 8 * (almostFlatLevelLength J 0 L 0 / R') +
      almostFlatTotalCurvature J 0 ρ 0 L + 4 * σ ^ 2 * (R' / r₁)) +
      2 * (5 / 4 * G + 20 * B ^ 2 * (9 * σ ^ 2 + 1) * (R' / r₁)) ≤
      (2 * (K₀ * m) + 8 * (3 * Real.pi * m) + (12 * Real.pi * σ * m + 4 * K₀ * m) +
        4 * σ ^ 2 * (R' / r₁)) +
      2 * (5 / 4 * ((B ^ 2 + 4) * (6 * Real.pi * σ * m + 2 * K₀ * m)) +
        20 * B ^ 2 * (9 * σ ^ 2 + 1) * (R' / r₁)) := by linarith
  set S₁ := 6 * K₀ + 24 * Real.pi + 12 * Real.pi * σ with hS₁
  set S₂ := 5 / 2 * (B ^ 2 + 4) * (6 * Real.pi * σ + 2 * K₀) with hS₂
  set S₃ := 4 * σ ^ 2 with hS₃
  set S₄ := 40 * B ^ 2 * (9 * σ ^ 2 + 1) with hS₄
  have regroup : (2 * (K₀ * m) + 8 * (3 * Real.pi * m) + (12 * Real.pi * σ * m + 4 * K₀ * m) +
        4 * σ ^ 2 * (R' / r₁)) +
      2 * (5 / 4 * ((B ^ 2 + 4) * (6 * Real.pi * σ * m + 2 * K₀ * m)) +
        20 * B ^ 2 * (9 * σ ^ 2 + 1) * (R' / r₁)) =
      m * (S₁ + S₂) + R' / r₁ * (S₃ + S₄) := by
    rw [hS₁, hS₂, hS₃, hS₄]
    ring
  have S0 : 0 ≤ S₁ + S₂ := by rw [hS₁, hS₂]; positivity
  have S0' : 0 ≤ S₃ + S₄ := by rw [hS₃, hS₄]; positivity
  have spread : m * (S₁ + S₂) + R' / r₁ * (S₃ + S₄) ≤
      (S₁ + S₂ + S₃ + S₄) * (m + R' / r₁) := by
    have e : (S₁ + S₂ + S₃ + S₄) * (m + R' / r₁) =
        m * (S₁ + S₂) + R' / r₁ * (S₃ + S₄) + ((S₃ + S₄) * m + (S₁ + S₂) * (R' / r₁)) := by ring
    rw [e]
    have : 0 ≤ (S₃ + S₄) * m + (S₁ + S₂) * (R' / r₁) :=
      add_nonneg (mul_nonneg S0' hm) (mul_nonneg S0 Rr)
    linarith
  have constant : almostFlatAreaConstant Cs K₀ = (S₁ + S₂ + S₃ + S₄) / 14 := by
    rw [almostFlatAreaConstant, ← hσ, ← hB, hS₁, hS₂, hS₃, hS₄]
  have target : (∫ t in (0:ℝ)..R', (1 - t / R') ^ 2 * almostFlatLevelLength J 0 L t) / R' ^ 2 ≤
      almostFlatAreaConstant Cs K₀ * (m + R' / r₁) := by
    rw [constant]
    have := absorbed.trans (step.trans (regroup ▸ spread))
    linarith
  have R2 : 0 < R' ^ 2 := by positivity
  rw [div_le_iff₀ R2] at target
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_strip_area_bound
