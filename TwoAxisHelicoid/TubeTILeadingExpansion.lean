import TwoAxisHelicoid.TubeTIPolarCalculus

/-!
# The leading polar term and the remainder

Branch-point-study §3, Lemmas 3.2–3.4, analytic glue (B2/B3). Let `F` be analytic on the strip
`|R| < r`, `2π`-periodic in `Θ`, with radial jets vanishing below `N`.

* `harmonic_profile_mode`: a solution of `P'' + N² P = 0` is `Re(c' e^{iNΘ})`.
* `polar_power_bound`: `|F(R, Θ)| ≤ C R^N`, uniformly in `Θ`.
* `angular_jets_vanish`: the radial jets of `∂_Θ F` and of `∂_Θ² F` also vanish below `N`.
* `polar_cartesian_power_bounds`: if `F = f ∘ branchPolar`, then
  `‖f'(R e^{iΘ})‖ ≤ C R^{N−1}` and `‖f''(R e^{iΘ})‖ ≤ C R^{N−2}`.
* `polar_leading_expansion`: if the leading coefficient is `Re(c' e^{iNΘ})`, then
  `F = t^N (Re(c' e^{iNφ}) + t Q)` with `Q` and `∂_φ Q` bounded and `Q` jointly continuous. These are
  exactly the hypotheses of `osserman_arc_datum_of_polar_expansion`.

**Clash-free copy (2026-11-29, batch 15).** This module is a verbatim copy of
TwoAxisHelicoid/TubeBranchLeadingExpansion.lean in the namespace `TwoAxisHelicoid.TI`. The original chain declares
`TwoAxisHelicoid.radialPartial`, which clashes with TwoAxisHelicoid/PolarLengthCalculus.lean, a dependency of
TwoAxisHelicoid/TubeStableDisk.lean and TwoAxisHelicoid/ConformalDomainRegularLocus.lean. So the original chain
cannot be imported together with the F6 Morrey-disk API. Use this `TwoAxisHelicoid.TI` chain instead.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.TI
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology NNReal Nat

/-! ### Harmonic profiles -/

theorem cos_sin_mode_re (a b x : ℝ) :
    a * Real.cos x + b * Real.sin x = (((a : ℂ) - (b : ℂ) * I) * exp ((x : ℂ) * I)).re := by
  rw [sub_mul, Complex.sub_re, Complex.re_ofReal_mul, mul_assoc, Complex.re_ofReal_mul,
    Complex.I_mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- **A solution of `P'' + N² P = 0` is a pure `N`-mode.** -/
theorem harmonic_profile_mode {P P' P'' : ℝ → ℝ} {N : ℕ} (N1 : 1 ≤ N)
    (d1 : ∀ Θ, HasDerivAt P (P' Θ) Θ) (d2 : ∀ Θ, HasDerivAt P' (P'' Θ) Θ)
    (ode : ∀ Θ, P'' Θ + (N : ℝ) ^ 2 * P Θ = 0) :
    ∀ Θ, P Θ = (((P 0 : ℂ) - ((P' 0 / N : ℝ) : ℂ) * I) * exp ((N : ℂ) * Θ * I)).re := by
  have Npos : (0 : ℝ) < N := by exact_mod_cast N1
  set a := P 0 with ha
  set b := P' 0 / N with hb
  set M : ℝ → ℝ := fun Θ => a * Real.cos (N * Θ) + b * Real.sin (N * Θ) with hM
  set M' : ℝ → ℝ := fun Θ => -(a * N) * Real.sin (N * Θ) + b * N * Real.cos (N * Θ) with hM'
  have inner : ∀ Θ : ℝ, HasDerivAt (fun x : ℝ => (N : ℝ) * x) N Θ := fun Θ => by
    simpa using (hasDerivAt_id Θ).const_mul (N : ℝ)
  have dM : ∀ Θ, HasDerivAt M (M' Θ) Θ := by
    intro Θ
    have h := (((inner Θ).cos).const_mul a).add (((inner Θ).sin).const_mul b)
    refine h.congr_deriv ?_
    simp only [hM']
    ring
  have dM' : ∀ Θ, HasDerivAt M' (-(N : ℝ) ^ 2 * M Θ) Θ := by
    intro Θ
    have h := (((inner Θ).sin).const_mul (-(a * N))).add (((inner Θ).cos).const_mul (b * N))
    refine h.congr_deriv ?_
    simp only [hM]
    ring
  set g : ℝ → ℝ := fun Θ => P Θ - M Θ with hg
  set g' : ℝ → ℝ := fun Θ => P' Θ - M' Θ with hg'
  have dg : ∀ Θ, HasDerivAt g (g' Θ) Θ := fun Θ => (d1 Θ).sub (dM Θ)
  have dg' : ∀ Θ, HasDerivAt g' (-(N : ℝ) ^ 2 * g Θ) Θ := by
    intro Θ
    refine ((d2 Θ).sub (dM' Θ)).congr_deriv ?_
    have := ode Θ
    simp only [hg]
    linarith
  set E : ℝ → ℝ := fun Θ => g' Θ ^ 2 + (N : ℝ) ^ 2 * g Θ ^ 2 with hE
  have dE : ∀ Θ, HasDerivAt E 0 Θ := by
    intro Θ
    have h := ((dg' Θ).fun_pow 2).add (((dg Θ).fun_pow 2).const_mul ((N : ℝ) ^ 2))
    refine h.congr_deriv ?_
    push_cast
    ring
  have const := is_const_of_deriv_eq_zero (fun Θ => (dE Θ).differentiableAt) (fun Θ => (dE Θ).deriv)
  have g0 : g 0 = 0 := by simp [hg, hM, ha]
  have g'0 : g' 0 = 0 := by
    simp only [hg', hM', hb, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add]
    field_simp
    ring
  have E0 : E 0 = 0 := by simp [hE, g0, g'0]
  intro Θ
  have EΘ : E Θ = 0 := by rw [const Θ 0, E0]
  have gΘ : g Θ = 0 := by
    have h1 : 0 ≤ g' Θ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ g Θ ^ 2 := sq_nonneg _
    have hEΘ : g' Θ ^ 2 + (N : ℝ) ^ 2 * g Θ ^ 2 = 0 := EΘ
    have h3 : (N : ℝ) ^ 2 * g Θ ^ 2 = 0 := by nlinarith
    have h4 : g Θ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h (by positivity)
      · exact h
    exact pow_eq_zero_iff two_ne_zero |>.mp h4
  have PM : P Θ = M Θ := by
    have : P Θ - M Θ = 0 := gΘ
    linarith
  rw [PM, show (N : ℂ) * Θ * I = ((N * Θ : ℝ) : ℂ) * I by push_cast; ring]
  exact cos_sin_mode_re a b (N * Θ)

/-! ### Power bounds -/

theorem branchPolar_periodic (R Θ : ℝ) : branchPolar R (Θ + 2 * Real.pi) = branchPolar R Θ := by
  unfold branchPolar
  rw [show ((Θ + 2 * Real.pi : ℝ) : ℂ) * I = (Θ : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem polar_coefficient_bounded {F : ℝ × ℝ → ℝ} {r : ℝ} (rpos : 0 < r)
    (analytic : AnalyticOnNhd ℝ F (polarStrip r))
    (periodic : ∀ p : ℝ × ℝ, F (p.1, p.2 + 2 * Real.pi) = F p) (N : ℕ) :
    ∃ M ≥ 0, ∀ Θ, |(radialPartial^[N] F) (0, Θ)| ≤ M := by
  have axis : ∀ Θ : ℝ, ((0 : ℝ), Θ) ∈ polarStrip r := fun Θ => by
    change |(0 : ℝ)| < r
    simpa using rpos
  have cont : ContinuousOn (fun Θ => (radialPartial^[N] F) (0, Θ)) (Icc 0 (2 * Real.pi)) :=
    fun Θ _ => (((radialPartial_iterate_analytic analytic N) _ (axis Θ)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  refine ⟨max M 0, le_max_right _ _, fun Θ => ?_⟩
  have per : Function.Periodic (fun ang => (radialPartial^[N] F) (0, ang)) (2 * Real.pi) :=
    fun ang => radialPartial_iterate_periodic periodic N (0, ang)
  obtain ⟨ang, hang, e⟩ := per.exists_mem_Ico₀ (by positivity) Θ
  have := hM ang (Ico_subset_Icc_self hang)
  rw [Real.norm_eq_abs] at this
  change |(radialPartial^[N] F) (0, Θ)| ≤ max M 0
  rw [show (radialPartial^[N] F) (0, Θ) = (radialPartial^[N] F) (0, ang) from e]
  exact this.trans (le_max_left _ _)

/-- **A uniform power bound.** -/
theorem polar_power_bound {F : ℝ × ℝ → ℝ} {r R₁ : ℝ} (rpos : 0 < r)
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) (R₁pos : 0 < R₁) (R₁r : R₁ < r)
    (periodic : ∀ p : ℝ × ℝ, F (p.1, p.2 + 2 * Real.pi) = F p) (N : ℕ)
    (vanish : ∀ d < N, ∀ Θ, (radialPartial^[d] F) (0, Θ) = 0) :
    ∃ C ≥ 0, ∀ R ∈ Icc 0 R₁, ∀ Θ, |F (R, Θ)| ≤ C * R ^ N := by
  obtain ⟨K, K0, hK⟩ := polar_uniform_taylor analytic R₁pos R₁r periodic N vanish
  obtain ⟨M, M0, hM⟩ := polar_coefficient_bounded rpos analytic periodic N
  refine ⟨M / (N ! : ℝ) + K * R₁, by positivity, fun R hR Θ => ?_⟩
  have h := hK R hR Θ
  have RN : 0 ≤ R ^ N := pow_nonneg hR.1 N
  have lead : |R ^ N / (N ! : ℝ) * (radialPartial^[N] F) (0, Θ)| ≤ M / (N ! : ℝ) * R ^ N := by
    rw [abs_mul, abs_div, abs_of_nonneg RN, abs_of_pos (by positivity : (0 : ℝ) < N !)]
    calc R ^ N / (N ! : ℝ) * |(radialPartial^[N] F) (0, Θ)| ≤ R ^ N / (N ! : ℝ) * M :=
          mul_le_mul_of_nonneg_left (hM Θ) (by positivity)
      _ = M / (N ! : ℝ) * R ^ N := by ring
  have tail : K * R ^ (N + 1) ≤ K * R₁ * R ^ N := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left hR.2 (mul_nonneg K0 RN)
    nlinarith
  calc |F (R, Θ)| ≤ |F (R, Θ) - R ^ N / (N ! : ℝ) * (radialPartial^[N] F) (0, Θ)| +
        |R ^ N / (N ! : ℝ) * (radialPartial^[N] F) (0, Θ)| := by
        have := abs_sub_abs_le_abs_sub (F (R, Θ)) (R ^ N / (N ! : ℝ) * (radialPartial^[N] F) (0, Θ))
        linarith
    _ ≤ K * R ^ (N + 1) + M / (N ! : ℝ) * R ^ N := add_le_add h lead
    _ ≤ (M / (N ! : ℝ) + K * R₁) * R ^ N := by nlinarith

/-- The angular derivative of a function vanishing on the axis vanishes there. -/
theorem angularPartial_axis_zero {G : ℝ × ℝ → ℝ} {r : ℝ} (rpos : 0 < r)
    (analytic : AnalyticOnNhd ℝ G (polarStrip r)) (zero : ∀ Θ, G (0, Θ) = 0) (Θ : ℝ) :
    angularPartial G (0, Θ) = 0 := by
  have mem : ((0 : ℝ), Θ) ∈ polarStrip r := by
    change |(0 : ℝ)| < r
    simpa using rpos
  have h1 := angular_hasDerivAt ((analytic _ mem).differentiableAt)
  have h2 : HasDerivAt (fun Θ' => G (((0 : ℝ), Θ).1, Θ')) 0 Θ := by
    have : (fun Θ' => G (((0 : ℝ), Θ).1, Θ')) = fun _ => (0 : ℝ) := funext fun Θ' => zero Θ'
    rw [this]
    exact hasDerivAt_const Θ 0
  exact h1.unique h2

/-- **The radial jets of `∂_Θ F` and `∂_Θ² F` vanish below `N` too.** -/
theorem angular_jets_vanish {F : ℝ × ℝ → ℝ} {r : ℝ} (rpos : 0 < r)
    (analytic : AnalyticOnNhd ℝ F (polarStrip r)) {N : ℕ}
    (vanish : ∀ d < N, ∀ Θ, (radialPartial^[d] F) (0, Θ) = 0) :
    (∀ d < N, ∀ Θ, (radialPartial^[d] (angularPartial F)) (0, Θ) = 0) ∧
      ∀ d < N, ∀ Θ, (radialPartial^[d] (angularPartial (angularPartial F))) (0, Θ) = 0 := by
  have mem : ∀ Θ : ℝ, ((0 : ℝ), Θ) ∈ polarStrip r := fun Θ => by
    change |(0 : ℝ)| < r
    simpa using rpos
  have first : ∀ d < N, ∀ Θ, (radialPartial^[d] (angularPartial F)) (0, Θ) = 0 := by
    intro d hd Θ
    rw [radialPartial_iterate_angular analytic d _ (mem Θ)]
    exact angularPartial_axis_zero rpos (radialPartial_iterate_analytic analytic d)
      (vanish d hd) Θ
  refine ⟨first, fun d hd Θ => ?_⟩
  have anA := angularPartial_analytic analytic
  rw [radialPartial_iterate_angular anA d _ (mem Θ)]
  exact angularPartial_axis_zero rpos (radialPartial_iterate_analytic anA d) (first d hd) Θ

theorem iterate_radial_succ (F : ℝ × ℝ → ℝ) (d : ℕ) :
    radialPartial^[d] (radialPartial F) = radialPartial^[d + 1] F :=
  (Function.iterate_succ_apply radialPartial d F).symm

/-- **Cartesian derivative bounds from polar jets.** -/
theorem polar_cartesian_power_bounds {f : ℂ → ℝ} {r : ℝ} (rpos : 0 < r)
    (analyticf : ∀ l ∈ ball (0:ℂ) r, l ≠ 0 → AnalyticAt ℝ f l)
    (analytic : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => f (branchPolar p.1 p.2)) (polarStrip r))
    {n : ℕ} (n2 : 2 ≤ n)
    (vanish : ∀ d < n, ∀ Θ,
      (radialPartial^[d] (fun p : ℝ × ℝ => f (branchPolar p.1 p.2))) (0, Θ) = 0) :
    ∃ C ≥ 0, ∃ R₁ > 0, ∀ R ∈ Ioc 0 R₁, ∀ Θ,
      ‖fderiv ℝ f (branchPolar R Θ)‖ ≤ C * R ^ (n - 1) ∧
        ‖fderiv ℝ (fderiv ℝ f) (branchPolar R Θ)‖ ≤ C * R ^ (n - 2) := by
  set F : ℝ × ℝ → ℝ := fun p => f (branchPolar p.1 p.2) with hF
  have periodic : ∀ p : ℝ × ℝ, F (p.1, p.2 + 2 * Real.pi) = F p := fun p => by
    change f (branchPolar p.1 (p.2 + 2 * Real.pi)) = f (branchPolar p.1 p.2)
    rw [branchPolar_periodic]
  set R₁ := r / 2 with hR₁
  have R₁pos : 0 < R₁ := by positivity
  have R₁r : R₁ < r := by linarith
  have anR := radialPartial_analytic analytic
  have anA := angularPartial_analytic analytic
  have anRR := radialPartial_analytic anR
  have anRA := radialPartial_analytic anA
  have anAA := angularPartial_analytic anA
  have perR := radialPartial_periodic periodic
  have perA := angularPartial_periodic periodic
  have perRR := radialPartial_periodic perR
  have perRA := radialPartial_periodic perA
  have perAA := angularPartial_periodic perA
  obtain ⟨vanA, vanAA⟩ := angular_jets_vanish rpos analytic vanish
  -- the five polar bounds
  obtain ⟨Ca, Ca0, ha⟩ := polar_power_bound rpos anR R₁pos R₁r perR (n - 1) (fun d hd Θ => by
    rw [iterate_radial_succ]
    exact vanish (d + 1) (by omega) Θ)
  obtain ⟨Cb, Cb0, hb⟩ := polar_power_bound rpos anA R₁pos R₁r perA n vanA
  obtain ⟨Cc, Cc0, hc⟩ := polar_power_bound rpos anRR R₁pos R₁r perRR (n - 2) (fun d hd Θ => by
    rw [iterate_radial_succ, iterate_radial_succ]
    exact vanish (d + 1 + 1) (by omega) Θ)
  obtain ⟨Cf, Cf0, hf⟩ := polar_power_bound rpos anRA R₁pos R₁r perRA (n - 1) (fun d hd Θ => by
    rw [iterate_radial_succ]
    exact vanA (d + 1) (by omega) Θ)
  obtain ⟨Cd, Cd0, hd⟩ := polar_power_bound rpos anAA R₁pos R₁r perAA n vanAA
  refine ⟨Ca + Cb + (Cc + 2 * (Cf + Cb) + (Cd + Ca)), by positivity, R₁, R₁pos, ?_⟩
  intro R hR Θ
  have hRI : R ∈ Icc 0 R₁ := ⟨hR.1.le, hR.2⟩
  have hl : branchPolar R Θ ∈ ball (0:ℂ) r := by
    rw [mem_ball, dist_zero_right, branchPolar_norm_abs, abs_of_pos hR.1]
    linarith [hR.2]
  have hl0 : branchPolar R Θ ≠ 0 := by
    intro h0
    have := branchPolar_norm_abs R Θ
    rw [h0, norm_zero, abs_of_pos hR.1] at this
    exact hR.1.ne this
  obtain ⟨bound1, bound2⟩ := polar_cartesian_bounds hR.1 (analyticf _ hl hl0)
  have pa := ha R hRI Θ
  have pb := hb R hRI Θ
  have pc := hc R hRI Θ
  have pf := hf R hRI Θ
  have pd := hd R hRI Θ
  have Rpos := hR.1
  -- power bookkeeping
  have p1 : R ^ (n - 1) = R * R ^ (n - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have p0 : R ^ n = R * R ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have R2 : 0 < R ^ (n - 2) := pow_pos Rpos _
  refine ⟨?_, ?_⟩
  · have hb' : |angularPartial F (R, Θ)| / R ≤ Cb * R ^ (n - 1) := by
      rw [div_le_iff₀ Rpos]
      calc |angularPartial F (R, Θ)| ≤ Cb * R ^ n := pb
        _ = Cb * R ^ (n - 1) * R := by rw [p0]; ring
    calc ‖fderiv ℝ f (branchPolar R Θ)‖ ≤ |radialPartial F (R, Θ)| + |angularPartial F (R, Θ)| / R :=
          bound1
      _ ≤ Ca * R ^ (n - 1) + Cb * R ^ (n - 1) := add_le_add pa hb'
      _ ≤ (Ca + Cb + (Cc + 2 * (Cf + Cb) + (Cd + Ca))) * R ^ (n - 1) := by
          have : 0 ≤ (Cc + 2 * (Cf + Cb) + (Cd + Ca)) * R ^ (n - 1) := by positivity
          nlinarith
  · have t1 : (|radialPartial (angularPartial F) (R, Θ)| + |angularPartial F (R, Θ)| / R) / R ≤
        (Cf + Cb) * R ^ (n - 2) := by
      rw [div_le_iff₀ Rpos]
      have hb' : |angularPartial F (R, Θ)| / R ≤ Cb * R ^ (n - 1) := by
        rw [div_le_iff₀ Rpos]
        calc |angularPartial F (R, Θ)| ≤ Cb * R ^ n := pb
          _ = Cb * R ^ (n - 1) * R := by rw [p0]; ring
      calc |radialPartial (angularPartial F) (R, Θ)| + |angularPartial F (R, Θ)| / R
          ≤ Cf * R ^ (n - 1) + Cb * R ^ (n - 1) := add_le_add pf hb'
        _ = (Cf + Cb) * R ^ (n - 2) * R := by rw [p1]; ring
    have t2 : (|angularPartial (angularPartial F) (R, Θ)| + R * |radialPartial F (R, Θ)|) / R ^ 2 ≤
        (Cd + Ca) * R ^ (n - 2) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : R * |radialPartial F (R, Θ)| ≤ R * (Ca * R ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left pa Rpos.le
      calc |angularPartial (angularPartial F) (R, Θ)| + R * |radialPartial F (R, Θ)|
          ≤ Cd * R ^ n + R * (Ca * R ^ (n - 1)) := add_le_add pd h1
        _ = (Cd + Ca) * R ^ (n - 2) * R ^ 2 := by rw [p0, p1]; ring
    calc ‖fderiv ℝ (fderiv ℝ f) (branchPolar R Θ)‖
        ≤ |radialPartial (radialPartial F) (R, Θ)| +
            2 * ((|radialPartial (angularPartial F) (R, Θ)| + |angularPartial F (R, Θ)| / R) / R) +
            (|angularPartial (angularPartial F) (R, Θ)| + R * |radialPartial F (R, Θ)|) / R ^ 2 :=
          bound2
      _ ≤ Cc * R ^ (n - 2) + 2 * ((Cf + Cb) * R ^ (n - 2)) + (Cd + Ca) * R ^ (n - 2) := by
          gcongr
      _ ≤ (Ca + Cb + (Cc + 2 * (Cf + Cb) + (Cd + Ca))) * R ^ (n - 2) := by
          have : 0 ≤ (Ca + Cb) * R ^ (n - 2) := by positivity
          nlinarith

/-! ### The expansion fed to the arc datum -/

/-- **The leading expansion.** If the leading radial coefficient is `Re(c' e^{iNΘ})`, then
`F = t^N (Re(c' e^{iNφ}) + t Q)` with `Q`, `∂_φ Q` bounded and `Q` jointly continuous. -/
theorem polar_leading_expansion {F : ℝ × ℝ → ℝ} {r : ℝ} (rpos : 0 < r)
    (analytic : AnalyticOnNhd ℝ F (polarStrip r))
    (periodic : ∀ p : ℝ × ℝ, F (p.1, p.2 + 2 * Real.pi) = F p) {N : ℕ}
    (vanish : ∀ d < N, ∀ Θ, (radialPartial^[d] F) (0, Θ) = 0) {c' : ℂ}
    (profile : ∀ Θ, (radialPartial^[N] F) (0, Θ) / (N ! : ℝ) = (c' * exp ((N : ℂ) * Θ * I)).re) :
    ∃ R₁ > 0, R₁ ≤ r / 2 ∧ ∃ K ≥ 0, ∃ Q Q' : ℝ → ℝ → ℝ,
      (∀ t ∈ Ioo 0 R₁, ∀ ang : ℝ,
        F (t, ang) = t ^ N * ((c' * exp ((N : ℂ) * ang * I)).re + t * Q t ang)) ∧
      (∀ t ∈ Ioo 0 R₁, ∀ ang : ℝ, |Q t ang| ≤ K) ∧
      (∀ t ∈ Ioo 0 R₁, ∀ ang : ℝ, HasDerivAt (Q t) (Q' t ang) ang ∧ |Q' t ang| ≤ K) ∧
      ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (Ioo 0 R₁ ×ˢ univ) := by
  set R₁ := r / 2 with hR₁
  have R₁pos : 0 < R₁ := by positivity
  have R₁r : R₁ < r := by linarith
  have mem : ∀ t ∈ Ioo (0 : ℝ) R₁, ∀ ang : ℝ, (t, ang) ∈ polarStrip r := by
    intro t ht ang
    change |t| < r
    rw [abs_of_pos ht.1]
    linarith [ht.2]
  have axis : ∀ ang : ℝ, ((0 : ℝ), ang) ∈ polarStrip r := fun ang => by
    change |(0 : ℝ)| < r
    simpa using rpos
  set P : ℝ → ℝ := fun ang => (radialPartial^[N] F) (0, ang) / (N ! : ℝ) with hP
  set P' : ℝ → ℝ := fun ang => angularPartial (radialPartial^[N] F) (0, ang) / (N ! : ℝ) with hP'
  have dP : ∀ ang, HasDerivAt P (P' ang) ang := fun ang =>
    (angular_hasDerivAt (((radialPartial_iterate_analytic analytic N) _ (axis ang)).differentiableAt)).div_const _
  set Q : ℝ → ℝ → ℝ := fun t ang => (F (t, ang) - t ^ N * P ang) / t ^ (N + 1) with hQ
  set Q' : ℝ → ℝ → ℝ := fun t ang => (angularPartial F (t, ang) - t ^ N * P' ang) / t ^ (N + 1) with hQ'
  obtain ⟨K₁, K₁0, hK₁⟩ := polar_uniform_taylor analytic R₁pos R₁r periodic N vanish
  have anA := angularPartial_analytic analytic
  have perA := angularPartial_periodic periodic
  obtain ⟨vanA, -⟩ := angular_jets_vanish rpos analytic vanish
  obtain ⟨K₂, K₂0, hK₂⟩ := polar_uniform_taylor anA R₁pos R₁r perA N vanA
  refine ⟨R₁, R₁pos, le_rfl, max K₁ K₂, le_max_of_le_left K₁0, Q, Q', ?_, ?_, ?_, ?_⟩
  · intro t ht ang
    have tN : t ^ (N + 1) ≠ 0 := pow_ne_zero _ ht.1.ne'
    have form : F (t, ang) = t ^ N * (P ang + t * Q t ang) := by
      simp only [hQ]
      field_simp
      ring
    rw [form, show P ang = (c' * exp ((N : ℂ) * ang * I)).re from profile ang]
  · intro t ht ang
    have tN : 0 < t ^ (N + 1) := pow_pos ht.1 _
    have h := hK₁ t ⟨ht.1.le, ht.2.le⟩ ang
    change |(F (t, ang) - t ^ N * P ang) / t ^ (N + 1)| ≤ max K₁ K₂
    rw [abs_div, abs_of_pos tN, div_le_iff₀ tN]
    have e : t ^ N * P ang = t ^ N / (N ! : ℝ) * (radialPartial^[N] F) (0, ang) := by
      simp only [hP]
      ring
    rw [e]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) tN.le)
  · intro t ht ang
    have tN : 0 < t ^ (N + 1) := pow_pos ht.1 _
    refine ⟨?_, ?_⟩
    · have hF := angular_hasDerivAt (p := (t, ang)) ((analytic _ (mem t ht ang)).differentiableAt)
      exact (hF.sub ((dP ang).const_mul (t ^ N))).div_const _
    · have h := hK₂ t ⟨ht.1.le, ht.2.le⟩ ang
      have comm : (radialPartial^[N] (angularPartial F)) (0, ang) =
          angularPartial (radialPartial^[N] F) (0, ang) :=
        radialPartial_iterate_angular analytic N _ (axis ang)
      change |(angularPartial F (t, ang) - t ^ N * P' ang) / t ^ (N + 1)| ≤ max K₁ K₂
      rw [abs_div, abs_of_pos tN, div_le_iff₀ tN]
      have e : t ^ N * P' ang = t ^ N / (N ! : ℝ) * (radialPartial^[N] (angularPartial F)) (0, ang) := by
        rw [comm]
        simp only [hP']
        ring
      rw [e]
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) tN.le)
  · intro q hq
    have hq1 : 0 < q.1 := hq.1.1
    have contF : ContinuousAt F q := (analytic q (mem q.1 hq.1 q.2)).continuousAt
    have contP : ContinuousAt (fun p : ℝ × ℝ => P p.2) q :=
      ((dP q.2).continuousAt).comp continuous_snd.continuousAt
    have num : ContinuousAt (fun p : ℝ × ℝ => F (p.1, p.2) - p.1 ^ N * P p.2) q :=
      contF.sub ((continuous_fst.pow N).continuousAt.mul contP)
    have den : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ (N + 1)) q := (continuous_fst.pow _).continuousAt
    exact (num.div den (pow_ne_zero _ hq1.ne')).continuousWithinAt

end TwoAxisHelicoid.TI

#print axioms TwoAxisHelicoid.TI.harmonic_profile_mode
#print axioms TwoAxisHelicoid.TI.polar_power_bound
#print axioms TwoAxisHelicoid.TI.polar_cartesian_power_bounds
#print axioms TwoAxisHelicoid.TI.polar_leading_expansion
