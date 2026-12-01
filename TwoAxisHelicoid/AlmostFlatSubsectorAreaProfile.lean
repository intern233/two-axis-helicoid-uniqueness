import TwoAxisHelicoid.AlmostFlatSubsectorRadial
import TwoAxisHelicoid.SquaredPositivePart

/-!
# CM I Lemma II.1.1, (II.1.15)–(II.1.17): the area test profile

The radial test of (II.1.15) is `φ(t) = P(t/ρ) (1 - t/R′)₊²`: the inner cutoff
`P(t/ρ)` (`0` for `t ≤ ρ/2`, `1` for `t ≥ ρ`) times CM's `ψ²` with
`ψ = (1 - t/R′)₊`; we use `ψ²` instead of CM's `ψ` so that the profile is `C¹`
(`TwoAxisHelicoid.SquaredPositivePart`). This module proves its regularity, support and
derivative bounds, and the two comparison integrals used in the absorption:
* `almost_flat_area_profile_energy`:
  `∫ φ′² ℓ ≤ 4/R′² ∫₀^{R′} (1 - t/R′)² ℓ + (B² + 4)/ρ · ℓ(ρ)`;
* `almost_flat_area_profile_potential`:
  `∫₀^{R′} (1 - t/R′)⁴ p ≤ ∫ φ² p + ∫₀^ρ p`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- The area profile `φ(t) = P(t/ρ) (1 - t/R′)₊²`. -/
def almostFlatAreaProfile (ρ R' t : ℝ) : ℝ :=
  almostFlatSideProfile (t / ρ) * squaredPositivePart (1 - t / R')

theorem almost_flat_area_profile_hasDerivAt (ρ R' t : ℝ) :
    HasDerivAt (almostFlatAreaProfile ρ R')
      (deriv almostFlatSideProfile (t / ρ) * (1 / ρ) * squaredPositivePart (1 - t / R') +
        almostFlatSideProfile (t / ρ) * (2 * max (1 - t / R') 0 * -(1 / R'))) t := by
  have dP : HasDerivAt (fun t => almostFlatSideProfile (t / ρ))
      (deriv almostFlatSideProfile (t / ρ) * (1 / ρ)) t := by
    have h := ((almost_flat_side_profile_smooth.differentiable (by simp)) (t / ρ)).hasDerivAt.comp t
      ((hasDerivAt_id' t).div_const ρ)
    exact h
  have dS : HasDerivAt (fun t => squaredPositivePart (1 - t / R'))
      (2 * max (1 - t / R') 0 * -(1 / R')) t := by
    have h := (squaredPositivePart_hasDerivAt (1 - t / R')).comp t
      (((hasDerivAt_id' t).div_const R').const_sub 1)
    exact h
  exact dP.fun_mul dS

theorem almost_flat_area_profile_c1 (ρ R' : ℝ) : ContDiff ℝ 1 (almostFlatAreaProfile ρ R') :=
  ((almost_flat_side_profile_smooth.comp (contDiff_id.div_const ρ)).of_le (by simp)).mul
    (squaredPositivePart_c1.comp (contDiff_const.sub (contDiff_id.div_const R')))

theorem almost_flat_area_profile_support {ρ R' : ℝ} (hρ : 0 < ρ) (hR : 0 < R') (t : ℝ)
    (ht : t ∉ Icc (ρ / 2) R') : almostFlatAreaProfile ρ R' t = 0 := by
  rcases not_and_or.mp ht with low | high
  · rw [almostFlatAreaProfile, almost_flat_side_profile_zero, zero_mul]
    rw [div_le_iff₀ hρ]
    linarith [not_le.mp low]
  · rw [almostFlatAreaProfile, squaredPositivePart]
    have : 1 - t / R' < 0 := by
      rw [sub_neg, one_lt_div hR]
      exact not_le.mp high
    rw [max_eq_right this.le]
    ring

/-- `0 ≤ φ ≤ 1` on `[0, R′]`. -/
theorem almost_flat_area_profile_range {ρ R' t : ℝ} (hR : 0 < R') (ht : t ∈ Icc 0 R') :
    0 ≤ almostFlatAreaProfile ρ R' t ∧ almostFlatAreaProfile ρ R' t ≤ 1 := by
  obtain ⟨p0, p1⟩ := almost_flat_side_profile_range (t / ρ)
  have q0 : 0 ≤ 1 - t / R' := by
    rw [sub_nonneg, div_le_one hR]
    exact ht.2
  have q1 : 1 - t / R' ≤ 1 := by
    have : 0 ≤ t / R' := div_nonneg ht.1 hR.le
    linarith
  have s0 : 0 ≤ squaredPositivePart (1 - t / R') := by
    rw [squaredPositivePart]
    positivity
  have s1 : squaredPositivePart (1 - t / R') ≤ 1 := by
    rw [squaredPositivePart, max_eq_left q0]
    nlinarith
  unfold almostFlatAreaProfile
  exact ⟨mul_nonneg p0 s0, by nlinarith⟩

/-- On `[ρ, R′]` the profile is `(1 - t/R′)²`, with derivative `-2(1 - t/R′)/R′`. -/
theorem almost_flat_area_profile_outer {ρ R' t : ℝ} (hρ : 0 < ρ) (hR : 0 < R')
    (ht : t ∈ Icc ρ R') :
    almostFlatAreaProfile ρ R' t = (1 - t / R') ^ 2 ∧
      deriv (almostFlatAreaProfile ρ R') t = -(2 / R') * (1 - t / R') := by
  have one : 1 ≤ t / ρ := by
    rw [one_le_div hρ]
    exact ht.1
  have q0 : 0 ≤ 1 - t / R' := by
    rw [sub_nonneg, div_le_one hR]
    exact ht.2
  have p1 := almost_flat_side_profile_one one
  have d0 : deriv almostFlatSideProfile (t / ρ) = 0 :=
    almost_flat_side_profile_deriv_zero (fun h => (not_lt.mpr one) h.2)
  constructor
  · rw [almostFlatAreaProfile, p1, squaredPositivePart, max_eq_left q0, one_mul]
  · rw [(almost_flat_area_profile_hasDerivAt ρ R' t).deriv, d0, p1, max_eq_left q0]
    ring

/-- The derivative bound `φ′² ≤ 2B²/ρ² + 8/R′²` on `[ρ/2, R′]`. -/
theorem almost_flat_area_profile_deriv_sq {ρ R' t : ℝ} (hρ : 0 < ρ) (hR : 0 < R')
    (ht : t ∈ Icc (ρ / 2) R') :
    deriv (almostFlatAreaProfile ρ R') t ^ 2 ≤
      2 * almostFlatProfileBound ^ 2 / ρ ^ 2 + 8 / R' ^ 2 := by
  rw [(almost_flat_area_profile_hasDerivAt ρ R' t).deriv]
  have t0 : 0 ≤ t := by linarith [ht.1]
  have q0 : 0 ≤ 1 - t / R' := by
    rw [sub_nonneg, div_le_one hR]
    exact ht.2
  have q1 : 1 - t / R' ≤ 1 := by
    have : 0 ≤ t / R' := div_nonneg t0 hR.le
    linarith
  rw [squaredPositivePart, max_eq_left q0]
  obtain ⟨p0, p1⟩ := almost_flat_side_profile_range (t / ρ)
  have dB := almost_flat_profile_deriv_le (t / ρ)
  set B := almostFlatProfileBound
  set d := deriv almostFlatSideProfile (t / ρ)
  set q := 1 - t / R'
  have first : (d * (1 / ρ) * q ^ 2) ^ 2 ≤ B ^ 2 / ρ ^ 2 := by
    have : |d * (1 / ρ) * q ^ 2| ≤ B * (1 / ρ) := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hρ), abs_of_nonneg (sq_nonneg q)]
      have hq2 : q ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ |d| * (1 / ρ) := by positivity
      calc |d| * (1 / ρ) * q ^ 2 ≤ |d| * (1 / ρ) * 1 := mul_le_mul_of_nonneg_left hq2 this
        _ ≤ B * (1 / ρ) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right dB (one_div_pos.mpr hρ).le
    have sq := sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
    calc (d * (1 / ρ) * q ^ 2) ^ 2 ≤ (B * (1 / ρ)) ^ 2 := sq
      _ = B ^ 2 / ρ ^ 2 := by field_simp
  have second : (almostFlatSideProfile (t / ρ) * (2 * q * -(1 / R'))) ^ 2 ≤ 4 / R' ^ 2 := by
    have e : (almostFlatSideProfile (t / ρ) * (2 * q * -(1 / R'))) ^ 2 =
        almostFlatSideProfile (t / ρ) ^ 2 * q ^ 2 * (4 / R' ^ 2) := by
      field_simp
      ring
    rw [e]
    have : almostFlatSideProfile (t / ρ) ^ 2 * q ^ 2 ≤ 1 := by
      have a : almostFlatSideProfile (t / ρ) ^ 2 ≤ 1 := by nlinarith
      have b : q ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (almostFlatSideProfile (t / ρ)), sq_nonneg q]
    have pos : 0 ≤ 4 / R' ^ 2 := by positivity
    nlinarith
  generalize d * (1 / ρ) * q ^ 2 = x at first ⊢
  generalize almostFlatSideProfile (t / ρ) * (2 * q * -(1 / R')) = y at second ⊢
  have two : 2 * B ^ 2 / ρ ^ 2 + 8 / R' ^ 2 = 2 * (B ^ 2 / ρ ^ 2) + 2 * (4 / R' ^ 2) := by ring
  rw [two]
  nlinarith [sq_nonneg (x - y)]

/-- `∫_{ρ/2}^{R′} φ′² ℓ ≤ 4/R′² ∫₀^{R′} (1 - t/R′)² ℓ + (B² + 4)/ρ · ℓ(ρ)`. -/
theorem almost_flat_area_profile_energy {ℓ : ℝ → ℝ} (cℓ : Continuous ℓ) {ρ R' : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R') (mono : MonotoneOn ℓ (Icc 0 R'))
    (nonneg : ∀ t ∈ Icc 0 R', 0 ≤ ℓ t) :
    ∫ t in (ρ / 2)..R', deriv (almostFlatAreaProfile ρ R') t ^ 2 * ℓ t ≤
      4 / R' ^ 2 * (∫ t in (0:ℝ)..R', (1 - t / R') ^ 2 * ℓ t) +
        (almostFlatProfileBound ^ 2 + 4) / ρ * ℓ ρ := by
  have hR : 0 < R' := hρ.trans_le hρR
  have cd : Continuous (deriv (almostFlatAreaProfile ρ R')) :=
    (almost_flat_area_profile_c1 ρ R').continuous_deriv le_rfl
  have cI : Continuous fun t => deriv (almostFlatAreaProfile ρ R') t ^ 2 * ℓ t :=
    (cd.pow 2).mul cℓ
  have cO : Continuous fun t => (1 - t / R') ^ 2 * ℓ t :=
    ((continuous_const.sub (continuous_id.div_const R')).pow 2).mul cℓ
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := ρ) (cI.intervalIntegrable _ _)
    (cI.intervalIntegrable _ _)]
  set K := 2 * almostFlatProfileBound ^ 2 / ρ ^ 2 + 8 / R' ^ 2 with hK
  have inner : (∫ t in (ρ / 2)..ρ, deriv (almostFlatAreaProfile ρ R') t ^ 2 * ℓ t) ≤
      K * ℓ ρ * (ρ / 2) := by
    have bound : ∀ t ∈ Icc (ρ / 2) ρ, deriv (almostFlatAreaProfile ρ R') t ^ 2 * ℓ t ≤
        K * ℓ ρ := by
      intro t ht
      have tR : t ∈ Icc (ρ / 2) R' := ⟨ht.1, ht.2.trans hρR⟩
      have t0 : t ∈ Icc 0 R' := ⟨by linarith [ht.1], ht.2.trans hρR⟩
      have ρ0 : ρ ∈ Icc 0 R' := ⟨hρ.le, hρR⟩
      have d2 := almost_flat_area_profile_deriv_sq hρ hR tR
      have ℓt := nonneg t t0
      have ℓle := mono t0 ρ0 ht.2
      calc deriv (almostFlatAreaProfile ρ R') t ^ 2 * ℓ t ≤ K * ℓ t :=
            mul_le_mul_of_nonneg_right d2 ℓt
        _ ≤ K * ℓ ρ := mul_le_mul_of_nonneg_left ℓle (by rw [hK]; positivity)
    have := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      (cI.intervalIntegrable _ _) intervalIntegrable_const bound
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have outer : (∫ t in ρ..R', deriv (almostFlatAreaProfile ρ R') t ^ 2 * ℓ t) =
      4 / R' ^ 2 * ∫ t in ρ..R', (1 - t / R') ^ 2 * ℓ t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hρR] at ht
    simp only
    rw [(almost_flat_area_profile_outer hρ hR ht).2]
    ring
  have split : (∫ t in (0:ℝ)..R', (1 - t / R') ^ 2 * ℓ t) =
      (∫ t in (0:ℝ)..ρ, (1 - t / R') ^ 2 * ℓ t) + ∫ t in ρ..R', (1 - t / R') ^ 2 * ℓ t :=
    (intervalIntegral.integral_add_adjacent_intervals (cO.intervalIntegrable _ _)
      (cO.intervalIntegrable _ _)).symm
  have head : 0 ≤ ∫ t in (0:ℝ)..ρ, (1 - t / R') ^ 2 * ℓ t :=
    intervalIntegral.integral_nonneg hρ.le
      (fun t ht => mul_nonneg (sq_nonneg _) (nonneg t ⟨ht.1, ht.2.trans hρR⟩))
  have coefficient : K * (ρ / 2) ≤ (almostFlatProfileBound ^ 2 + 4) / ρ := by
    rw [hK]
    have e : (2 * almostFlatProfileBound ^ 2 / ρ ^ 2 + 8 / R' ^ 2) * (ρ / 2) =
        almostFlatProfileBound ^ 2 / ρ + 4 * ρ / R' ^ 2 := by
      field_simp
      ring
    rw [e]
    have : 4 * ρ / R' ^ 2 ≤ 4 / ρ := by
      rw [div_le_div_iff₀ (by positivity) hρ]
      nlinarith
    rw [add_div]
    linarith
  have ℓρ : 0 ≤ ℓ ρ := nonneg ρ ⟨hρ.le, hρR⟩
  have coefficient' := mul_le_mul_of_nonneg_right coefficient ℓρ
  have four : 0 ≤ 4 / R' ^ 2 := by positivity
  nlinarith [inner, outer, split, head, coefficient', mul_le_mul_of_nonneg_left head four]

/-- `∫₀^{R′} (1 - t/R′)⁴ p ≤ ∫_{ρ/2}^{R′} φ² p + ∫₀^ρ p` for `p ≥ 0`. -/
theorem almost_flat_area_profile_potential {p : ℝ → ℝ} (cp : Continuous p) {ρ R' : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R') (nonneg : ∀ t ∈ Ioo 0 R', 0 ≤ p t) :
    ∫ t in (0:ℝ)..R', (1 - t / R') ^ 4 * p t ≤
      (∫ t in (ρ / 2)..R', almostFlatAreaProfile ρ R' t ^ 2 * p t) + ∫ t in (0:ℝ)..ρ, p t := by
  have hR : 0 < R' := hρ.trans_le hρR
  have cφ : Continuous (almostFlatAreaProfile ρ R') := (almost_flat_area_profile_c1 ρ R').continuous
  have c4 : Continuous fun t => (1 - t / R') ^ 4 * p t :=
    ((continuous_const.sub (continuous_id.div_const R')).pow 4).mul cp
  have cφp : Continuous fun t => almostFlatAreaProfile ρ R' t ^ 2 * p t := (cφ.pow 2).mul cp
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := ρ) (c4.intervalIntegrable _ _)
    (c4.intervalIntegrable _ _)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := ρ / 2) (b := ρ)
    (cφp.intervalIntegrable _ _) (cφp.intervalIntegrable _ _)]
  have first : (∫ t in (0:ℝ)..ρ, (1 - t / R') ^ 4 * p t) ≤ ∫ t in (0:ℝ)..ρ, p t := by
    apply almost_flat_integral_mono_Ioo hρ.le (c4.intervalIntegrable _ _)
      (cp.intervalIntegrable _ _)
    intro t ht
    have p0 := nonneg t ⟨ht.1, ht.2.trans_le hρR⟩
    have q0 : 0 ≤ 1 - t / R' := by
      rw [sub_nonneg, div_le_one hR]
      exact (ht.2.trans_le hρR).le
    have q1 : 1 - t / R' ≤ 1 := by
      have : 0 ≤ t / R' := div_nonneg ht.1.le hR.le
      linarith
    have : (1 - t / R') ^ 4 ≤ 1 := pow_le_one₀ q0 q1
    nlinarith
  have second : (∫ t in ρ..R', (1 - t / R') ^ 4 * p t) =
      ∫ t in ρ..R', almostFlatAreaProfile ρ R' t ^ 2 * p t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hρR] at ht
    simp only
    rw [(almost_flat_area_profile_outer hρ hR ht).1]
    ring
  have third : 0 ≤ ∫ t in (ρ / 2)..ρ, almostFlatAreaProfile ρ R' t ^ 2 * p t := by
    apply almost_flat_integral_nonneg_Ioo (by linarith) (cφp.intervalIntegrable _ _)
    intro t ht
    exact mul_nonneg (sq_nonneg _) (nonneg t ⟨by linarith [ht.1], ht.2.trans_le hρR⟩)
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_area_profile_deriv_sq
#print axioms TwoAxisHelicoid.almost_flat_area_profile_energy
#print axioms TwoAxisHelicoid.almost_flat_area_profile_potential
