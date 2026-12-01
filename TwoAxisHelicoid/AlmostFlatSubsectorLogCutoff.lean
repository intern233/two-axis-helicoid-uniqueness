import TwoAxisHelicoid.AlmostFlatSubsectorLevelBound

/-!
# CM I Lemma II.1.1, (II.1.20)–(II.1.21): the logarithmic cutoff

`ψ(t) = P(t/a) P(log(t/a)/log Ω) P(log(b/t)/log Ω)` is a smooth version of
CM's logarithmic cutoff (II.1.20): it vanishes outside `[a√Ω, b/√Ω]`, equals
`1` on `[aΩ, b/Ω]`, and `|ψ′| ≤ B/(t log Ω)` on the two transition intervals.
The factor `P(t/a)` makes it vanish for `t ≤ a/2`, so it is smooth on `ℝ`.

`almost_flat_log_cutoff_energy` (II.1.21): if `ℓ(t) ≤ C t` on `[a√Ω, b/√Ω]`, then
`∫ ψ′² ℓ ≤ B² C / log Ω`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- The smooth logarithmic cutoff of (II.1.20). -/
def almostFlatLogCutoff (a b Ω t : ℝ) : ℝ :=
  almostFlatSideProfile (t / a) * almostFlatSideProfile (Real.log (t / a) / Real.log Ω) *
    almostFlatSideProfile (Real.log (b / t) / Real.log Ω)

theorem almost_flat_log_cutoff_smooth {a b Ω : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContDiff ℝ ∞ (almostFlatLogCutoff a b Ω) := by
  have P := almost_flat_side_profile_smooth
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < a / 2
  · have zero : almostFlatLogCutoff a b Ω =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      rw [almostFlatLogCutoff, almost_flat_side_profile_zero, zero_mul, zero_mul]
      rw [div_le_iff₀ ha]
      linarith [mem_Iio.mp hu]
    exact contDiffAt_const.congr_of_eventuallyEq zero
  · have tpos : 0 < t := by linarith [not_lt.mp ht]
    have l1 : ContDiffAt ℝ ∞ (fun u => Real.log (u / a)) t :=
      (Real.contDiffAt_log.mpr (div_pos tpos ha).ne').comp t (contDiffAt_id.div_const a)
    have l2 : ContDiffAt ℝ ∞ (fun u => Real.log (b / u)) t :=
      (Real.contDiffAt_log.mpr (div_pos hb tpos).ne').comp t
        (contDiffAt_const.div contDiffAt_id tpos.ne')
    exact ((P.contDiffAt.comp t (contDiffAt_id.div_const a)).mul
      (P.contDiffAt.comp t (l1.div_const _))).mul (P.contDiffAt.comp t (l2.div_const _))

theorem almost_flat_log_cutoff_range (a b Ω t : ℝ) :
    0 ≤ almostFlatLogCutoff a b Ω t ∧ almostFlatLogCutoff a b Ω t ≤ 1 := by
  obtain ⟨p0, p1⟩ := almost_flat_side_profile_range (t / a)
  obtain ⟨q0, q1⟩ := almost_flat_side_profile_range (Real.log (t / a) / Real.log Ω)
  obtain ⟨r0, r1⟩ := almost_flat_side_profile_range (Real.log (b / t) / Real.log Ω)
  unfold almostFlatLogCutoff
  refine ⟨mul_nonneg (mul_nonneg p0 q0) r0, ?_⟩
  have pq : almostFlatSideProfile (t / a) * almostFlatSideProfile (Real.log (t / a) / Real.log Ω)
      ≤ 1 := by nlinarith
  nlinarith [mul_nonneg p0 q0]

/-- `log x / log Ω < 1/2` when `0 < x < √Ω`. -/
private theorem almost_flat_log_half {Ω x : ℝ} (hΩ : 1 < Ω) (hx : 0 < x) (small : x < Real.sqrt Ω) :
    Real.log x / Real.log Ω < 1 / 2 := by
  have logΩ : 0 < Real.log Ω := Real.log_pos hΩ
  rw [div_lt_iff₀ logΩ]
  have := Real.log_lt_log hx small
  rw [Real.log_sqrt (by linarith)] at this
  linarith

/-- `1 ≤ log x / log Ω` when `Ω ≤ x`. -/
private theorem almost_flat_log_one {Ω x : ℝ} (hΩ : 1 < Ω) (big : Ω ≤ x) :
    1 ≤ Real.log x / Real.log Ω := by
  have logΩ : 0 < Real.log Ω := Real.log_pos hΩ
  rw [le_div_iff₀ logΩ, one_mul]
  exact Real.log_le_log (by linarith) big

theorem almost_flat_log_cutoff_support {a b Ω : ℝ} (ha : 0 < a) (hb : 0 < b) (hΩ : 1 < Ω)
    (t : ℝ) (ht : t ∉ Icc (a * Real.sqrt Ω) (b / Real.sqrt Ω)) : almostFlatLogCutoff a b Ω t = 0 := by
  have sΩ : 0 < Real.sqrt Ω := Real.sqrt_pos.mpr (by linarith)
  by_cases small : t ≤ a / 2
  · rw [almostFlatLogCutoff, almost_flat_side_profile_zero, zero_mul, zero_mul]
    rw [div_le_iff₀ ha]
    linarith
  have tpos : 0 < t := by linarith [not_le.mp small]
  rcases not_and_or.mp ht with low | high
  · have : t / a < Real.sqrt Ω := by
      rw [div_lt_iff₀ ha]
      linarith [not_le.mp low]
    rw [almostFlatLogCutoff, almost_flat_side_profile_zero (x := Real.log (t / a) / Real.log Ω),
      mul_zero, zero_mul]
    exact (almost_flat_log_half hΩ (div_pos tpos ha) this).le
  · have : b / t < Real.sqrt Ω := by
      rw [div_lt_iff₀ tpos]
      have := not_le.mp high
      rw [div_lt_iff₀ sΩ] at this
      linarith
    rw [almostFlatLogCutoff, almost_flat_side_profile_zero (x := Real.log (b / t) / Real.log Ω),
      mul_zero]
    exact (almost_flat_log_half hΩ (div_pos hb tpos) this).le

theorem almost_flat_log_cutoff_one {a b Ω t : ℝ} (ha : 0 < a) (hΩ : 1 < Ω)
    (ht : t ∈ Icc (a * Ω) (b / Ω)) : almostFlatLogCutoff a b Ω t = 1 := by
  have Ωpos : 0 < Ω := by linarith
  have tpos : 0 < t := lt_of_lt_of_le (mul_pos ha Ωpos) ht.1
  have r1 : Ω ≤ t / a := by rw [le_div_iff₀ ha]; linarith [ht.1]
  have r2 : Ω ≤ b / t := by
    rw [le_div_iff₀ tpos]
    have := ht.2
    rw [le_div_iff₀ Ωpos] at this
    linarith
  rw [almostFlatLogCutoff, almost_flat_side_profile_one (by linarith : 1 ≤ t / a),
    almost_flat_side_profile_one (almost_flat_log_one hΩ r1),
    almost_flat_side_profile_one (almost_flat_log_one hΩ r2)]
  ring

/-- On `(a, b/Ω)` the cutoff is `P(log(t/a)/log Ω)`. -/
theorem almost_flat_log_cutoff_deriv_inner {a b Ω t : ℝ} (ha : 0 < a) (hΩ : 1 < Ω)
    (ht : t ∈ Ioo a (b / Ω)) :
    deriv (almostFlatLogCutoff a b Ω) t =
      deriv almostFlatSideProfile (Real.log (t / a) / Real.log Ω) * (1 / (t * Real.log Ω)) := by
  have Ωpos : 0 < Ω := by linarith
  have tpos : 0 < t := ha.trans ht.1
  have local_eq : almostFlatLogCutoff a b Ω =ᶠ[𝓝 t]
      fun u => almostFlatSideProfile (Real.log (u / a) / Real.log Ω) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have upos : 0 < u := ha.trans hu.1
    have r2 : Ω ≤ b / u := by
      rw [le_div_iff₀ upos]
      have := hu.2
      rw [lt_div_iff₀ Ωpos] at this
      linarith
    rw [almostFlatLogCutoff, almost_flat_side_profile_one (by rw [le_div_iff₀ ha]; linarith [hu.1]),
      almost_flat_side_profile_one (almost_flat_log_one hΩ r2)]
    ring
  rw [local_eq.deriv_eq]
  have dlog : HasDerivAt (fun u => Real.log (u / a) / Real.log Ω) (1 / (t * Real.log Ω)) t := by
    have h := (((hasDerivAt_id' t).div_const a).log (div_pos tpos ha).ne').div_const (Real.log Ω)
    convert h using 1
    field_simp
  exact ((almost_flat_side_profile_smooth.differentiable (by simp) _).hasDerivAt.comp t
    dlog).deriv

/-- On `(aΩ, ∞)` the cutoff is `P(log(b/t)/log Ω)`. -/
theorem almost_flat_log_cutoff_deriv_outer {a b Ω t : ℝ} (ha : 0 < a) (hb : 0 < b) (hΩ : 1 < Ω)
    (ht : a * Ω < t) :
    deriv (almostFlatLogCutoff a b Ω) t =
      deriv almostFlatSideProfile (Real.log (b / t) / Real.log Ω) * (-(1 / (t * Real.log Ω))) := by
  have Ωpos : 0 < Ω := by linarith
  have tpos : 0 < t := lt_trans (mul_pos ha Ωpos) ht
  have local_eq : almostFlatLogCutoff a b Ω =ᶠ[𝓝 t]
      fun u => almostFlatSideProfile (Real.log (b / u) / Real.log Ω) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have r1 : Ω ≤ u / a := by rw [le_div_iff₀ ha]; linarith [mem_Ioi.mp hu]
    rw [almostFlatLogCutoff, almost_flat_side_profile_one (by linarith : 1 ≤ u / a),
      almost_flat_side_profile_one (almost_flat_log_one hΩ r1)]
    ring
  rw [local_eq.deriv_eq]
  have dlog : HasDerivAt (fun u => Real.log (b / u) / Real.log Ω) (-(1 / (t * Real.log Ω))) t := by
    have hdiv : HasDerivAt (fun u => b / u) ((0 * t - b * 1) / t ^ 2) t :=
      (hasDerivAt_const t b).div (hasDerivAt_id' t) tpos.ne'
    have h := (hdiv.log (div_pos hb tpos).ne').div_const (Real.log Ω)
    convert h using 1
    field_simp
    ring
  exact ((almost_flat_side_profile_smooth.differentiable (by simp) _).hasDerivAt.comp t
    dlog).deriv

private theorem almost_flat_log_piece {d B C ℓt t L : ℝ} (hd : |d| ≤ B) (ht : 0 < t) (hL : 0 < L)
    (hℓ0 : 0 ≤ ℓt) (hℓ : ℓt ≤ C * t) :
    (d * (1 / (t * L))) ^ 2 * ℓt ≤ B ^ 2 * C / L ^ 2 * t⁻¹ := by
  have B0 : 0 ≤ B := (abs_nonneg d).trans hd
  have d2 : d ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg d) hd 2
  have main : d ^ 2 * ℓt ≤ B ^ 2 * (C * t) := mul_le_mul d2 hℓ hℓ0 (sq_nonneg B)
  have e : (d * (1 / (t * L))) ^ 2 * ℓt = d ^ 2 * ℓt / (t * L) ^ 2 := by field_simp
  have e2 : B ^ 2 * C / L ^ 2 * t⁻¹ = B ^ 2 * (C * t) / (t * L) ^ 2 := by field_simp
  rw [e, e2]
  exact div_le_div_of_nonneg_right main (by positivity)

/-- (II.1.21): `∫ ψ′² ℓ ≤ B² C / log Ω` when `ℓ(t) ≤ C t` on the support of `ψ`. -/
theorem almost_flat_log_cutoff_energy {ℓ : ℝ → ℝ} (cℓ : Continuous ℓ) {a b Ω C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hΩ : 1 < Ω) (plateau : a * Ω ≤ b / Ω) (hC : 0 ≤ C)
    (nonneg : ∀ t ∈ Icc (a * Real.sqrt Ω) (b / Real.sqrt Ω), 0 ≤ ℓ t)
    (bound : ∀ t ∈ Icc (a * Real.sqrt Ω) (b / Real.sqrt Ω), ℓ t ≤ C * t) :
    ∫ t in (a * Real.sqrt Ω)..(b / Real.sqrt Ω), deriv (almostFlatLogCutoff a b Ω) t ^ 2 * ℓ t ≤
      almostFlatProfileBound ^ 2 * C / Real.log Ω := by
  set B := almostFlatProfileBound with hB
  have Ωpos : 0 < Ω := by linarith
  have logΩ : 0 < Real.log Ω := Real.log_pos hΩ
  set q := Real.sqrt Ω with hq
  have q1 : 1 < q := by rw [hq]; exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have qpos : 0 < q := by linarith
  have qq : q * q = Ω := Real.mul_self_sqrt Ωpos.le
  have qΩ : q < Ω := by nlinarith
  have logq : Real.log q = Real.log Ω / 2 := Real.log_sqrt Ωpos.le
  have t1 : a * q < a * Ω := mul_lt_mul_of_pos_left qΩ ha
  have t3 : b / Ω < b / q := div_lt_div_of_pos_left hb qpos qΩ
  have cd : Continuous (deriv (almostFlatLogCutoff a b Ω)) :=
    (almost_flat_log_cutoff_smooth ha hb).continuous_deriv (by simp)
  have cI : Continuous fun t => deriv (almostFlatLogCutoff a b Ω) t ^ 2 * ℓ t := (cd.pow 2).mul cℓ
  have inside : ∀ t, a * q ≤ t → t ≤ b / q → t ∈ Icc (a * q) (b / q) := fun t h1 h2 => ⟨h1, h2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (b := a * Ω)
    (cI.intervalIntegrable _ _) (cI.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := a * Ω) (b := b / Ω)
    (cI.intervalIntegrable _ _) (cI.intervalIntegrable _ _)]
  set K := B ^ 2 * C / Real.log Ω ^ 2 with hK
  have K0 : 0 ≤ K := by positivity
  have invInt : ∀ {p₁ p₂ : ℝ}, 0 < p₁ → p₁ ≤ p₂ →
      IntervalIntegrable (fun t : ℝ => K * t⁻¹) volume p₁ p₂ := by
    intro p₁ p₂ h1 h12
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply continuousOn_inv₀.mono
    intro x hx
    rw [uIcc_of_le h12] at hx
    exact ne_of_gt (h1.trans_le hx.1)
  have invVal : ∀ {p₁ p₂ : ℝ}, 0 < p₁ → 0 < p₂ →
      (∫ t in p₁..p₂, K * t⁻¹) = K * Real.log (p₂ / p₁) := by
    intro p₁ p₂ h1 h2
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h1 h2]
  have ratio1 : a * Ω / (a * q) = q := by
    field_simp
    nlinarith [qq]
  have ratio3 : b / q / (b / Ω) = q := by
    field_simp
    nlinarith [qq]
  have aq : 0 < a * q := mul_pos ha qpos
  have bΩ : 0 < b / Ω := div_pos hb Ωpos
  -- the first transition interval
  have first : (∫ t in (a * q)..(a * Ω), deriv (almostFlatLogCutoff a b Ω) t ^ 2 * ℓ t) ≤
      K * (Real.log Ω / 2) := by
    have val : (∫ t in (a * q)..(a * Ω), K * t⁻¹) = K * (Real.log Ω / 2) := by
      rw [invVal aq (mul_pos ha Ωpos), ratio1, logq]
    rw [← val]
    apply almost_flat_integral_mono_Ioo t1.le (cI.intervalIntegrable _ _) (invInt aq t1.le)
    intro t ht
    have tpos : 0 < t := aq.trans ht.1
    have inner : t ∈ Ioo a (b / Ω) :=
      ⟨lt_of_le_of_lt (le_mul_of_one_le_right ha.le q1.le) ht.1, ht.2.trans_le plateau⟩
    rw [almost_flat_log_cutoff_deriv_inner ha hΩ inner]
    have mem := inside t ht.1.le ((ht.2.trans_le plateau).le.trans t3.le)
    exact almost_flat_log_piece (almost_flat_profile_deriv_le _) tpos logΩ (nonneg t mem)
      (bound t mem)
  -- the plateau
  have middle : (∫ t in (a * Ω)..(b / Ω), deriv (almostFlatLogCutoff a b Ω) t ^ 2 * ℓ t) ≤ 0 := by
    have := almost_flat_integral_mono_Ioo plateau (cI.intervalIntegrable _ _)
      (intervalIntegrable_const (c := (0:ℝ))) (fun t ht => by
        have tpos : 0 < t := (mul_pos ha Ωpos).trans ht.1
        have inner : t ∈ Ioo a (b / Ω) :=
          ⟨lt_trans (lt_mul_of_one_lt_right ha hΩ) ht.1, ht.2⟩
        rw [almost_flat_log_cutoff_deriv_inner ha hΩ inner]
        have big : 1 < Real.log (t / a) / Real.log Ω := by
          rw [lt_div_iff₀ logΩ, one_mul]
          apply Real.log_lt_log Ωpos
          rw [lt_div_iff₀ ha]
          linarith [ht.1]
        rw [almost_flat_side_profile_deriv_zero (fun h => (not_lt.mpr big.le) h.2)]
        simp)
    simpa using this
  -- the last transition interval
  have last : (∫ t in (b / Ω)..(b / q), deriv (almostFlatLogCutoff a b Ω) t ^ 2 * ℓ t) ≤
      K * (Real.log Ω / 2) := by
    have val : (∫ t in (b / Ω)..(b / q), K * t⁻¹) = K * (Real.log Ω / 2) := by
      rw [invVal bΩ (div_pos hb qpos), ratio3, logq]
    rw [← val]
    apply almost_flat_integral_mono_Ioo t3.le (cI.intervalIntegrable _ _) (invInt bΩ t3.le)
    intro t ht
    have tpos : 0 < t := bΩ.trans ht.1
    have outer : a * Ω < t := lt_of_le_of_lt plateau ht.1
    rw [almost_flat_log_cutoff_deriv_outer ha hb hΩ outer]
    have mem := inside t ((t1.le.trans plateau).trans ht.1.le) ht.2.le
    have e : (deriv almostFlatSideProfile (Real.log (b / t) / Real.log Ω) *
        (-(1 / (t * Real.log Ω)))) ^ 2 =
        (deriv almostFlatSideProfile (Real.log (b / t) / Real.log Ω) *
        (1 / (t * Real.log Ω))) ^ 2 := by ring
    rw [e]
    exact almost_flat_log_piece (almost_flat_profile_deriv_le _) tpos logΩ (nonneg t mem)
      (bound t mem)
  have total : K * (Real.log Ω / 2) + 0 + K * (Real.log Ω / 2) = B ^ 2 * C / Real.log Ω := by
    rw [hK]
    field_simp
    ring
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_log_cutoff_smooth
#print axioms TwoAxisHelicoid.almost_flat_log_cutoff_support
#print axioms TwoAxisHelicoid.almost_flat_log_cutoff_one
#print axioms TwoAxisHelicoid.almost_flat_log_cutoff_energy
