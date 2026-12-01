import TwoAxisHelicoid.AlmostFlatSubsectorSide

/-!
# CM I Lemma II.1.1, (II.1.13): per-level bounds for the side cutoff

For the side cutoff `χ = P(w/r) P(w̃/r)` of `TwoAxisHelicoid.AlmostFlatSubsectorSide`, at
every level `0 < t < R`:
* the lateral energy is `e(t) ≤ 4 B² ((1/t + a)² r² + 1) / r`
  (`almost_flat_side_energy_bound`), when `0 ≤ V ≤ 2a²` and `∂_t J ≥ 0` on the
  base; `B` bounds `|P′|`;
* the lateral potential loss is `q(t) ≤ 2 V₀ r` when `0 ≤ V ≤ V₀`
  (`almost_flat_side_loss_bound`).

Both come from the substitution `y = w(t, s)`, `dy = J ds`, which turns the
level integrals into integrals of the profile over `[0, ℓ(t)]`. No pointwise
bound on the geodesic curvature of the base curve is used.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- `∫₀^ℓ G(y/r) dy ≤ K r` for `0 ≤ G ≤ K` vanishing on `[1, ∞)`. -/
theorem almost_flat_profile_integral_le {G : ℝ → ℝ} (continuous : Continuous G) {K r ℓ : ℝ}
    (hr : 0 < r) (hℓ : 0 ≤ ℓ) (nonneg : ∀ x, 0 ≤ G x) (bound : ∀ x, G x ≤ K)
    (vanish : ∀ x, 1 ≤ x → G x = 0) : ∫ y in (0:ℝ)..ℓ, G (y / r) ≤ K * r := by
  have hK : 0 ≤ K := (nonneg 0).trans (bound 0)
  have cG : Continuous fun y => G (y / r) := continuous.comp (continuous_id.div_const r)
  rcases le_or_gt ℓ r with small | large
  · calc (∫ y in (0:ℝ)..ℓ, G (y / r)) ≤ ∫ _ in (0:ℝ)..ℓ, K :=
          intervalIntegral.integral_mono_on hℓ (cG.intervalIntegrable _ _)
            intervalIntegrable_const (fun y _ => bound _)
      _ = K * ℓ := by simp [mul_comm]
      _ ≤ K * r := mul_le_mul_of_nonneg_left small hK
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := r) (cG.intervalIntegrable _ _)
      (cG.intervalIntegrable _ _)]
    have tail : (∫ y in r..ℓ, G (y / r)) = 0 := by
      have zero : ∀ y ∈ uIcc r ℓ, G (y / r) = (fun _ => (0:ℝ)) y := by
        intro y hy
        rw [uIcc_of_le large.le] at hy
        exact vanish _ ((one_le_div hr).mpr hy.1)
      rw [intervalIntegral.integral_congr zero]
      simp
    rw [tail, add_zero]
    calc (∫ y in (0:ℝ)..r, G (y / r)) ≤ ∫ _ in (0:ℝ)..r, K :=
          intervalIntegral.integral_mono_on hr.le (cG.intervalIntegrable _ _)
            intervalIntegrable_const (fun y _ => bound _)
      _ = K * r := by simp [mul_comm]

/-- Substitution `y = w(t, s)`: `∫₀ᴸ G(w) J ds = ∫₀^ℓ G`. -/
theorem almost_flat_side_substitution {J : ℂ → ℝ} (continuousJ : Continuous J) {G : ℝ → ℝ}
    (continuousG : Continuous G) (L t : ℝ) :
    (∫ s in (0:ℝ)..L, G (almostFlatSideArclength J (polarParameterCLM (t, s))) *
        J (polarParameterCLM (t, s))) =
      ∫ y in (0:ℝ)..almostFlatLevelLength J 0 L t, G y := by
  have slice := almost_flat_slice_continuous continuousJ t
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := L)
    (f := fun s => ∫ σ in (0:ℝ)..s, J (polarParameterCLM (t, σ)))
    (f' := fun s => J (polarParameterCLM (t, s)))
    (fun s _ => (slice.integral_hasStrictDerivAt 0 s).hasDerivAt) slice.continuousOn continuousG
  simp only [Function.comp_def, intervalIntegral.integral_same] at h
  simp only [almost_flat_side_arclength_at]
  exact h

/-- Substitution `y = w̃(t, s)`: `∫₀ᴸ G(w̃) J ds = ∫₀^ℓ G`. -/
theorem almost_flat_side_cosubstitution {J : ℂ → ℝ} (continuousJ : Continuous J) {G : ℝ → ℝ}
    (continuousG : Continuous G) (L t : ℝ) :
    (∫ s in (0:ℝ)..L, G (almostFlatSideCoArclength J L (polarParameterCLM (t, s))) *
        J (polarParameterCLM (t, s))) =
      ∫ y in (0:ℝ)..almostFlatLevelLength J 0 L t, G y := by
  have slice := almost_flat_slice_continuous continuousJ t
  set ℓ := almostFlatLevelLength J 0 L t with hℓ
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := L)
    (f := fun s => ℓ - ∫ σ in (0:ℝ)..s, J (polarParameterCLM (t, σ)))
    (f' := fun s => -J (polarParameterCLM (t, s)))
    (fun s _ => ((slice.integral_hasStrictDerivAt 0 s).hasDerivAt).const_sub ℓ)
    slice.neg.continuousOn continuousG
  simp only [Function.comp_def, intervalIntegral.integral_same, sub_zero, mul_neg,
    intervalIntegral.integral_neg] at h
  have atL : ℓ - ∫ σ in (0:ℝ)..L, J (polarParameterCLM (t, σ)) = 0 := by
    rw [hℓ, almostFlatLevelLength, sub_self]
  rw [atL] at h
  have hs : (∫ y in ℓ..0, G y) = -∫ y in (0:ℝ)..ℓ, G y := intervalIntegral.integral_symm 0 ℓ
  rw [hs] at h
  have value : ∀ s, almostFlatSideCoArclength J L (polarParameterCLM (t, s)) =
      ℓ - ∫ σ in (0:ℝ)..s, J (polarParameterCLM (t, σ)) := by
    intro s
    rw [almostFlatSideCoArclength, almost_flat_side_arclength_at, polarParameterCLM_re]
  simp only [value]
  linarith

/-- The partial derivatives of the side cutoff. -/
theorem almost_flat_side_cutoff_fderiv {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J) (L r t s : ℝ) :
    fderiv ℝ (almostFlatSideCutoff J L r) (polarParameterCLM (t, s)) 1 =
        deriv almostFlatSideProfile (almostFlatSideArclength J (polarParameterCLM (t, s)) / r) *
            (almostFlatLevelCurvature J 0 s t / r) *
            almostFlatSideProfile (almostFlatSideCoArclength J L (polarParameterCLM (t, s)) / r) +
          almostFlatSideProfile (almostFlatSideArclength J (polarParameterCLM (t, s)) / r) *
            (deriv almostFlatSideProfile
                (almostFlatSideCoArclength J L (polarParameterCLM (t, s)) / r) *
              (almostFlatLevelCurvature J s L t / r)) ∧
      fderiv ℝ (almostFlatSideCutoff J L r) (polarParameterCLM (t, s)) I =
        deriv almostFlatSideProfile (almostFlatSideArclength J (polarParameterCLM (t, s)) / r) *
            (J (polarParameterCLM (t, s)) / r) *
            almostFlatSideProfile (almostFlatSideCoArclength J L (polarParameterCLM (t, s)) / r) +
          almostFlatSideProfile (almostFlatSideArclength J (polarParameterCLM (t, s)) / r) *
            (deriv almostFlatSideProfile
                (almostFlatSideCoArclength J L (polarParameterCLM (t, s)) / r) *
              (-J (polarParameterCLM (t, s)) / r)) := by
  have dP : ∀ x, HasDerivAt almostFlatSideProfile (deriv almostFlatSideProfile x) x :=
    fun x => ((almost_flat_side_profile_smooth.differentiable (by simp)) x).hasDerivAt
  have dχ := (almost_flat_side_cutoff_smooth smooth L r).differentiable (by simp)
  have dw := (almost_flat_side_arclength_smooth smooth).differentiable (by simp)
  have dv := (almost_flat_side_coarclength_smooth smooth L).differentiable (by simp)
  constructor
  · have line := almost_flat_ray_hasDerivAt dχ s t
    have lw := almost_flat_ray_hasDerivAt dw s t
    have lv := almost_flat_ray_hasDerivAt dv s t
    rw [radialPartial, almost_flat_side_arclength_fderiv_one smooth] at lw
    rw [radialPartial, almost_flat_side_coarclength_fderiv_one smooth] at lv
    have prod := ((dP _).comp t (lw.div_const r)).fun_mul ((dP _).comp t (lv.div_const r))
    exact line.unique prod
  · have line := almost_flat_lateral_hasDerivAt (t := t) (s := s) (dχ _)
    have lw := almost_flat_lateral_hasDerivAt (t := t) (s := s) (dw _)
    have lv := almost_flat_lateral_hasDerivAt (t := t) (s := s) (dv _)
    rw [almost_flat_side_arclength_fderiv_I smooth] at lw
    rw [almost_flat_side_coarclength_fderiv_I smooth] at lv
    have prod := ((dP _).comp s (lw.div_const r)).fun_mul ((dP _).comp s (lv.div_const r))
    exact line.unique prod

private theorem almost_flat_side_energy_algebra {j r A d₁ d₂ k₁ k₂ p₁ p₂ : ℝ} (hj : 0 < j)
    (hr : 0 < r) (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) (hp₂ : 0 ≤ p₂ ∧ p₂ ≤ 1)
    (h₁ : d₁ ^ 2 * (k₁ / r) ^ 2 ≤ d₁ ^ 2 * (A / r) ^ 2)
    (h₂ : d₂ ^ 2 * (k₂ / r) ^ 2 ≤ d₂ ^ 2 * (A / r) ^ 2) :
    j * (d₁ * (k₁ / r) * p₂ + p₁ * (d₂ * (k₂ / r))) ^ 2 +
        (d₁ * (j / r) * p₂ + p₁ * (d₂ * (-j / r))) ^ 2 / j ≤
      (2 * (A ^ 2 + 1) / r ^ 2) * (d₁ ^ 2 * j + d₂ ^ 2 * j) := by
  have sq2 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 :=
    fun x y => by nlinarith [sq_nonneg (x - y)]
  have q₁ : p₁ ^ 2 ≤ 1 := by nlinarith
  have q₂ : p₂ ^ 2 ≤ 1 := by nlinarith
  have drop₂ : ∀ x : ℝ, (x * p₂) ^ 2 ≤ x ^ 2 := fun x => by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) q₂
  have drop₁ : ∀ x : ℝ, (p₁ * x) ^ 2 ≤ x ^ 2 := fun x => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) q₁
  have X : (d₁ * (k₁ / r) * p₂ + p₁ * (d₂ * (k₂ / r))) ^ 2 ≤
      2 * (d₁ ^ 2 * (A / r) ^ 2) + 2 * (d₂ ^ 2 * (A / r) ^ 2) := by
    have a : (d₁ * (k₁ / r) * p₂) ^ 2 ≤ d₁ ^ 2 * (k₁ / r) ^ 2 :=
      (drop₂ (d₁ * (k₁ / r))).trans_eq (by ring)
    have b : (p₁ * (d₂ * (k₂ / r))) ^ 2 ≤ d₂ ^ 2 * (k₂ / r) ^ 2 :=
      (drop₁ (d₂ * (k₂ / r))).trans_eq (by ring)
    linarith [sq2 (d₁ * (k₁ / r) * p₂) (p₁ * (d₂ * (k₂ / r)))]
  have Y : (d₁ * (j / r) * p₂ + p₁ * (d₂ * (-j / r))) ^ 2 ≤
      2 * (d₁ ^ 2 * (j / r) ^ 2) + 2 * (d₂ ^ 2 * (j / r) ^ 2) := by
    have a : (d₁ * (j / r) * p₂) ^ 2 ≤ d₁ ^ 2 * (j / r) ^ 2 :=
      (drop₂ (d₁ * (j / r))).trans_eq (by ring)
    have b : (p₁ * (d₂ * (-j / r))) ^ 2 ≤ d₂ ^ 2 * (j / r) ^ 2 :=
      (drop₁ (d₂ * (-j / r))).trans_eq (by ring)
    linarith [sq2 (d₁ * (j / r) * p₂) (p₁ * (d₂ * (-j / r)))]
  have first : j * (d₁ * (k₁ / r) * p₂ + p₁ * (d₂ * (k₂ / r))) ^ 2 ≤
      j * (2 * (d₁ ^ 2 * (A / r) ^ 2) + 2 * (d₂ ^ 2 * (A / r) ^ 2)) :=
    mul_le_mul_of_nonneg_left X hj.le
  have second : (d₁ * (j / r) * p₂ + p₁ * (d₂ * (-j / r))) ^ 2 / j ≤
      (2 * (d₁ ^ 2 * (j / r) ^ 2) + 2 * (d₂ ^ 2 * (j / r) ^ 2)) / j :=
    div_le_div_of_nonneg_right Y hj.le
  have value : j * (2 * (d₁ ^ 2 * (A / r) ^ 2) + 2 * (d₂ ^ 2 * (A / r) ^ 2)) +
      (2 * (d₁ ^ 2 * (j / r) ^ 2) + 2 * (d₂ ^ 2 * (j / r) ^ 2)) / j =
      (2 * (A ^ 2 + 1) / r ^ 2) * (d₁ ^ 2 * j + d₂ ^ 2 * j) := by
    field_simp
  linarith

/-- (II.1.13), lateral energy: `e(t) ≤ 4 B² ((1/t + a)² r² + 1) / r` when `0 ≤ V ≤ 2a²`. -/
theorem almost_flat_side_energy_bound {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L R a r : ℝ} (hL : 0 < L) (ha : 0 < a) (hr : 0 < r)
    (potential : ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ 2 * a ^ 2)
    (convex : ∀ σ ∈ Icc 0 L, 0 ≤ radialPartial J (polarParameterCLM (0, σ)))
    {t : ℝ} (ht : t ∈ Ioo 0 R) :
    almostFlatSideEnergy J (almostFlatSideCutoff J L r) L t ≤
      4 * almostFlatProfileBound ^ 2 * (((1 / t + a) * r) ^ 2 + 1) / r := by
  set B := almostFlatProfileBound with hB
  set A := (1 / t + a) * r with hA
  have Apos : 0 < 1 / t + a := by have := one_div_pos.mpr ht.1; linarith
  have continuousJ := smooth.continuous
  have dPc : Continuous (deriv almostFlatSideProfile) :=
    almost_flat_side_profile_smooth.continuous_deriv (by simp)
  -- the pointwise bound
  have pointwise : ∀ s ∈ Icc (0:ℝ) L,
      J (polarParameterCLM (t, s)) *
          fderiv ℝ (almostFlatSideCutoff J L r) (polarParameterCLM (t, s)) 1 ^ 2 +
        fderiv ℝ (almostFlatSideCutoff J L r) (polarParameterCLM (t, s)) I ^ 2 /
          J (polarParameterCLM (t, s)) ≤
      (2 * (A ^ 2 + 1) / r ^ 2) *
        ((deriv almostFlatSideProfile
            (almostFlatSideArclength J (polarParameterCLM (t, s)) / r)) ^ 2 *
            J (polarParameterCLM (t, s)) +
          (deriv almostFlatSideProfile
            (almostFlatSideCoArclength J L (polarParameterCLM (t, s)) / r)) ^ 2 *
            J (polarParameterCLM (t, s))) := by
    intro s hs
    obtain ⟨f1, fI⟩ := almost_flat_side_cutoff_fderiv smooth L r t s
    rw [f1, fI]
    obtain ⟨k₁0, k₁1⟩ := almost_flat_level_riccati smooth positive ha potential convex ht
      le_rfl hs.1 hs.2
    obtain ⟨k₂0, k₂1⟩ := almost_flat_level_riccati smooth positive ha potential convex ht
      hs.1 hs.2 le_rfl
    have hw := almost_flat_side_arclength_at J t s
    have hv := almost_flat_side_coarclength_at continuousJ L t s
    have riccati : ∀ {k ℓ : ℝ}, 0 ≤ k → k ≤ (1 / t + a) * ℓ → ∀ {x : ℝ}, x = ℓ →
        (deriv almostFlatSideProfile (x / r)) ^ 2 * (k / r) ^ 2 ≤
          (deriv almostFlatSideProfile (x / r)) ^ 2 * (A / r) ^ 2 := by
      intro k ℓ k0 k1 x hx
      by_cases zero : deriv almostFlatSideProfile (x / r) = 0
      · rw [zero]
        simp
      · have inside : x / r ∈ Ioo (1 / 2 : ℝ) 1 := by
          by_contra out
          exact zero (almost_flat_side_profile_deriv_zero out)
        have small : x < r := by
          have := inside.2
          rwa [div_lt_one hr] at this
        have kA : k ≤ A := by
          rw [hA]
          calc k ≤ (1 / t + a) * ℓ := k1
            _ ≤ (1 / t + a) * r := by
              rw [← hx]
              exact mul_le_mul_of_nonneg_left small.le Apos.le
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have : k / r ≤ A / r := div_le_div_of_nonneg_right kA hr.le
        have : 0 ≤ k / r := div_nonneg k0 hr.le
        nlinarith
    exact almost_flat_side_energy_algebra (positive _) hr
      (almost_flat_side_profile_range _) (almost_flat_side_profile_range _)
      (riccati k₁0 k₁1 hw) (riccati k₂0 k₂1 hv)
  -- integrate and substitute
  have i1 : IntervalIntegrable (fun s => (deriv almostFlatSideProfile
      (almostFlatSideArclength J (polarParameterCLM (t, s)) / r)) ^ 2 *
        J (polarParameterCLM (t, s))) volume 0 L := by
    apply Continuous.intervalIntegrable
    exact ((dPc.comp (((almost_flat_side_arclength_smooth smooth).continuous.comp
      (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))).div_const
        r)).pow 2).mul (almost_flat_slice_continuous continuousJ t)
  have i2 : IntervalIntegrable (fun s => (deriv almostFlatSideProfile
      (almostFlatSideCoArclength J L (polarParameterCLM (t, s)) / r)) ^ 2 *
        J (polarParameterCLM (t, s))) volume 0 L := by
    apply Continuous.intervalIntegrable
    exact ((dPc.comp (((almost_flat_side_coarclength_smooth smooth L).continuous.comp
      (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))).div_const
        r)).pow 2).mul (almost_flat_slice_continuous continuousJ t)
  have integrandContinuous : Continuous fun s : ℝ =>
      J (polarParameterCLM (t, s)) *
          fderiv ℝ (almostFlatSideCutoff J L r) (polarParameterCLM (t, s)) 1 ^ 2 +
        fderiv ℝ (almostFlatSideCutoff J L r) (polarParameterCLM (t, s)) I ^ 2 /
          J (polarParameterCLM (t, s)) := by
    have dχ := (almost_flat_side_cutoff_smooth smooth L r).continuous_fderiv (n := ∞) (by simp)
    exact almost_flat_slice_continuous (G := fun z => J z *
        fderiv ℝ (almostFlatSideCutoff J L r) z 1 ^ 2 +
          fderiv ℝ (almostFlatSideCutoff J L r) z I ^ 2 / J z)
      ((continuousJ.mul ((dχ.clm_apply continuous_const).pow 2)).add
        (((dχ.clm_apply continuous_const).pow 2).div continuousJ
          (fun z => (positive z).ne'))) t
  have mono := intervalIntegral.integral_mono_on hL.le (integrandContinuous.intervalIntegrable _ _)
    ((i1.add i2).const_mul _) pointwise
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2] at mono
  have sub1 := almost_flat_side_substitution
    (G := fun y => (deriv almostFlatSideProfile (y / r)) ^ 2) continuousJ
    ((dPc.comp (continuous_id.div_const r)).pow 2) L t
  have sub2 := almost_flat_side_cosubstitution
    (G := fun y => (deriv almostFlatSideProfile (y / r)) ^ 2) continuousJ
    ((dPc.comp (continuous_id.div_const r)).pow 2) L t
  beta_reduce at sub1 sub2
  rw [sub1, sub2] at mono
  have ℓ0 : 0 ≤ almostFlatLevelLength J 0 L t :=
    almost_flat_level_length_nonneg positive hL.le t
  have profile : (∫ y in (0:ℝ)..almostFlatLevelLength J 0 L t,
      (deriv almostFlatSideProfile (y / r)) ^ 2) ≤ B ^ 2 * r := by
    apply almost_flat_profile_integral_le (G := fun x => (deriv almostFlatSideProfile x) ^ 2)
      (dPc.pow 2) hr ℓ0 (fun x => sq_nonneg _)
    · intro x
      have := almost_flat_profile_deriv_le x
      rw [← hB] at this
      nlinarith [abs_nonneg (deriv almostFlatSideProfile x), sq_abs (deriv almostFlatSideProfile x)]
    · intro x hx
      rw [almost_flat_side_profile_deriv_zero (fun h => (not_lt.mpr hx) h.2)]
      ring
  have coef : 0 ≤ 2 * (A ^ 2 + 1) / r ^ 2 := by positivity
  have total := mul_le_mul_of_nonneg_left (add_le_add profile profile) coef
  have value : 2 * (A ^ 2 + 1) / r ^ 2 * (B ^ 2 * r + B ^ 2 * r) =
      4 * B ^ 2 * (A ^ 2 + 1) / r := by
    field_simp
    ring
  unfold almostFlatSideEnergy
  linarith

/-- (II.1.13), lateral potential loss: `q(t) ≤ 2 V₀ r` when `0 ≤ V ≤ V₀`. -/
theorem almost_flat_side_loss_bound {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L R V₀ r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (potential : ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ V₀)
    {t : ℝ} (ht : t ∈ Ioo 0 R) :
    almostFlatSideLoss J (almostFlatSideCutoff J L r) L t ≤ 2 * V₀ * r := by
  have continuousJ := smooth.continuous
  have Pc : Continuous almostFlatSideProfile := almost_flat_side_profile_smooth.continuous
  have V0 : 0 ≤ V₀ := by
    have member : polarParameterCLM (t, L / 2) ∈ almostFlatStrip L R := by
      simp only [almostFlatStrip, mem_ofPred_eq, polarParameterCLM_re, polarParameterCLM_im]
      exact ⟨ht.1, ht.2, by linarith, by linarith⟩
    exact (potential _ member).1.trans (potential _ member).2
  have pointwise : ∀ s ∈ Ioo (0:ℝ) L,
      almostFlatPotential J (polarParameterCLM (t, s)) * J (polarParameterCLM (t, s)) *
          (1 - almostFlatSideCutoff J L r (polarParameterCLM (t, s)) ^ 2) ≤
        V₀ * ((1 - almostFlatSideProfile
            (almostFlatSideArclength J (polarParameterCLM (t, s)) / r) ^ 2) *
            J (polarParameterCLM (t, s)) +
          (1 - almostFlatSideProfile
            (almostFlatSideCoArclength J L (polarParameterCLM (t, s)) / r) ^ 2) *
            J (polarParameterCLM (t, s))) := by
    intro s hs
    have member : polarParameterCLM (t, s) ∈ almostFlatStrip L R := by
      simp only [almostFlatStrip, mem_ofPred_eq, polarParameterCLM_re, polarParameterCLM_im]
      exact ⟨ht.1, ht.2, hs.1, hs.2⟩
    obtain ⟨v0, v1⟩ := potential _ member
    obtain ⟨a0, a1⟩ := almost_flat_side_profile_range
      (almostFlatSideArclength J (polarParameterCLM (t, s)) / r)
    obtain ⟨b0, b1⟩ := almost_flat_side_profile_range
      (almostFlatSideCoArclength J L (polarParameterCLM (t, s)) / r)
    set p₁ := almostFlatSideProfile (almostFlatSideArclength J (polarParameterCLM (t, s)) / r)
    set p₂ := almostFlatSideProfile (almostFlatSideCoArclength J L (polarParameterCLM (t, s)) / r)
    have jpos := positive (polarParameterCLM (t, s))
    have cut : almostFlatSideCutoff J L r (polarParameterCLM (t, s)) = p₁ * p₂ := rfl
    rw [cut]
    have prod0 : 0 ≤ p₁ * p₂ := mul_nonneg a0 b0
    have prod1 : p₁ * p₂ ≤ 1 := by nlinarith
    have loss : 0 ≤ 1 - (p₁ * p₂) ^ 2 := by nlinarith
    have split : 1 - (p₁ * p₂) ^ 2 ≤ (1 - p₁ ^ 2) + (1 - p₂ ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by nlinarith : p₁ ^ 2 ≤ 1))
        (sub_nonneg.mpr (by nlinarith : p₂ ^ 2 ≤ 1))]
    calc almostFlatPotential J (polarParameterCLM (t, s)) * J (polarParameterCLM (t, s)) *
          (1 - (p₁ * p₂) ^ 2) ≤ V₀ * J (polarParameterCLM (t, s)) * (1 - (p₁ * p₂) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ loss
          exact mul_le_mul_of_nonneg_right v1 jpos.le
      _ ≤ V₀ * J (polarParameterCLM (t, s)) * ((1 - p₁ ^ 2) + (1 - p₂ ^ 2)) :=
          mul_le_mul_of_nonneg_left split (mul_nonneg V0 jpos.le)
      _ = _ := by ring
  have g1 : Continuous fun x : ℝ => 1 - almostFlatSideProfile x ^ 2 :=
    continuous_const.sub (Pc.pow 2)
  have i1 : IntervalIntegrable (fun s => (1 - almostFlatSideProfile
      (almostFlatSideArclength J (polarParameterCLM (t, s)) / r) ^ 2) *
        J (polarParameterCLM (t, s))) volume 0 L := by
    apply Continuous.intervalIntegrable
    exact (g1.comp (((almost_flat_side_arclength_smooth smooth).continuous.comp
      (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))).div_const
        r)).mul (almost_flat_slice_continuous continuousJ t)
  have i2 : IntervalIntegrable (fun s => (1 - almostFlatSideProfile
      (almostFlatSideCoArclength J L (polarParameterCLM (t, s)) / r) ^ 2) *
        J (polarParameterCLM (t, s))) volume 0 L := by
    apply Continuous.intervalIntegrable
    exact (g1.comp (((almost_flat_side_coarclength_smooth smooth L).continuous.comp
      (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))).div_const
        r)).mul (almost_flat_slice_continuous continuousJ t)
  have integrandContinuous : Continuous fun s : ℝ =>
      almostFlatPotential J (polarParameterCLM (t, s)) * J (polarParameterCLM (t, s)) *
        (1 - almostFlatSideCutoff J L r (polarParameterCLM (t, s)) ^ 2) :=
    almost_flat_slice_continuous (G := fun z => almostFlatPotential J z * J z *
        (1 - almostFlatSideCutoff J L r z ^ 2))
      (((almost_flat_potential_smooth smooth positive).continuous.mul continuousJ).mul
        (continuous_const.sub ((almost_flat_side_cutoff_smooth smooth L r).continuous.pow 2))) t
  have mono := almost_flat_integral_mono_Ioo hL.le (integrandContinuous.intervalIntegrable _ _)
    ((i1.add i2).const_mul _) pointwise
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2] at mono
  have sub1 := almost_flat_side_substitution
    (G := fun y => 1 - almostFlatSideProfile (y / r) ^ 2) continuousJ
    (g1.comp (continuous_id.div_const r)) L t
  have sub2 := almost_flat_side_cosubstitution
    (G := fun y => 1 - almostFlatSideProfile (y / r) ^ 2) continuousJ
    (g1.comp (continuous_id.div_const r)) L t
  beta_reduce at sub1 sub2
  rw [sub1, sub2] at mono
  have ℓ0 : 0 ≤ almostFlatLevelLength J 0 L t :=
    almost_flat_level_length_nonneg positive hL.le t
  have profile : (∫ y in (0:ℝ)..almostFlatLevelLength J 0 L t,
      (1 - almostFlatSideProfile (y / r) ^ 2)) ≤ 1 * r := by
    apply almost_flat_profile_integral_le (G := fun x => 1 - almostFlatSideProfile x ^ 2)
      g1 hr ℓ0
    · intro x
      obtain ⟨a0, a1⟩ := almost_flat_side_profile_range x
      nlinarith
    · intro x
      have := (almost_flat_side_profile_range x).1
      nlinarith
    · intro x hx
      rw [almost_flat_side_profile_one hx]
      ring
  have total := mul_le_mul_of_nonneg_left (add_le_add profile profile) V0
  unfold almostFlatSideLoss
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_profile_integral_le
#print axioms TwoAxisHelicoid.almost_flat_side_substitution
#print axioms TwoAxisHelicoid.almost_flat_side_cosubstitution
#print axioms TwoAxisHelicoid.almost_flat_side_cutoff_fderiv
#print axioms TwoAxisHelicoid.almost_flat_side_energy_bound
#print axioms TwoAxisHelicoid.almost_flat_side_loss_bound
