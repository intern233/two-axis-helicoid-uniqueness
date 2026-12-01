import TwoAxisHelicoid.TubeTILeadingExpansion

/-!
# The leading polar coefficient is a harmonic mode

Branch-point-study §3, Lemma 3.3, step 3. Let `F` be real-analytic on the strip `|R| < r`,
`2π`-periodic in `Θ`, with radial jets vanishing below `N ≥ 2`. If the polar Laplacian satisfies
`|R² ∂_R² F + R ∂_R F + ∂_Θ² F| ≤ K R^{N+1}` for small `R > 0`, then the leading coefficient
`P(Θ) = ∂_R^N F(0, Θ)/N!` solves `P'' + N² P = 0`. Hence `P(Θ) = Re(c' e^{iNΘ})`, with `c' ≠ 0`
when `P ≢ 0`.

The proof inserts the three uniform radial Taylor expansions of `∂_R² F`, `∂_R F` and `∂_Θ² F`.
Their leading terms add up to `R^N (N² P + P'')`, and the remainders are `O(R^{N+1})`.

**Clash-free copy (2026-11-29, batch 15).** This module is a verbatim copy of
TwoAxisHelicoid/TubeBranchLeadingHarmonic.lean in the namespace `TwoAxisHelicoid.TI`. The original chain declares
`TwoAxisHelicoid.radialPartial`, which clashes with TwoAxisHelicoid/PolarLengthCalculus.lean, a dependency of
TwoAxisHelicoid/TubeStableDisk.lean and TwoAxisHelicoid/ConformalDomainRegularLocus.lean. So the original chain
cannot be imported together with the F6 Morrey-disk API. Use this `TwoAxisHelicoid.TI` chain instead.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.TI
open Complex Set Metric Filter Topology Nat
open scoped Topology

/-- A real number bounded by `C R` for every small `R > 0` vanishes. -/
theorem eq_zero_of_abs_le_mul_small {A C R₁ : ℝ} (R₁pos : 0 < R₁)
    (bound : ∀ R ∈ Ioo 0 R₁, |A| ≤ C * R) : A = 0 := by
  by_contra hA
  have Apos : 0 < |A| := abs_pos.mpr hA
  have C0 : 0 ≤ C := by
    by_contra hC
    push Not at hC
    have h := bound (R₁ / 2) ⟨by positivity, by linarith⟩
    have : C * (R₁ / 2) < 0 := mul_neg_of_neg_of_pos hC (by positivity)
    linarith [abs_nonneg A]
  set R := min (R₁ / 2) (|A| / (2 * (C + 1))) with hR
  have Rpos : 0 < R := lt_min (by positivity) (by positivity)
  have RR₁ : R < R₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hb := bound R ⟨Rpos, RR₁⟩
  have hRA : R ≤ |A| / (2 * (C + 1)) := min_le_right _ _
  have h1 : C * R ≤ C * (|A| / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hRA C0
  have h2 : C * (|A| / (2 * (C + 1))) < |A| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos Apos (by linarith : (0:ℝ) < C + 2)]
  linarith

/-- `(M+1)! = (M+1) M!` and `(M+2)! = (M+2)(M+1) M!` over `ℝ`. -/
theorem factorial_succ_real (M : ℕ) : (((M + 1)! : ℕ) : ℝ) = ((M : ℝ) + 1) * (M ! : ℝ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem factorial_succ_succ_real (M : ℕ) :
    (((M + 2)! : ℕ) : ℝ) = ((M : ℝ) + 2) * ((M : ℝ) + 1) * (M ! : ℝ) := by
  rw [show M + 2 = (M + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

/-- **The leading polar coefficient solves `P'' + N² P = 0`.** -/
theorem polar_leading_profile_ode {F : ℝ × ℝ → ℝ} {r : ℝ} (rpos : 0 < r)
    (analytic : AnalyticOnNhd ℝ F (polarStrip r))
    (periodic : ∀ p : ℝ × ℝ, F (p.1, p.2 + 2 * Real.pi) = F p) {N : ℕ} (N2 : 2 ≤ N)
    (vanish : ∀ d < N, ∀ Θ, (radialPartial^[d] F) (0, Θ) = 0)
    {K R₂ : ℝ} (R₂pos : 0 < R₂)
    (laplacian : ∀ R ∈ Ioo 0 R₂, ∀ Θ : ℝ,
      |R ^ 2 * radialPartial (radialPartial F) (R, Θ) + R * radialPartial F (R, Θ) +
        angularPartial (angularPartial F) (R, Θ)| ≤ K * R ^ (N + 1))
    (Θ : ℝ) :
    angularPartial (angularPartial (radialPartial^[N] F)) (0, Θ) +
      (N : ℝ) ^ 2 * (radialPartial^[N] F) (0, Θ) = 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  set R₁ := min (r / 2) (R₂ / 2) with hR₁
  have R₁pos : 0 < R₁ := lt_min (by positivity) (by positivity)
  have R₁r : R₁ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have R₁R₂ : R₁ < R₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have axis : ∀ Θ' : ℝ, ((0:ℝ), Θ') ∈ polarStrip r := fun Θ' => by
    change |(0:ℝ)| < r
    simpa using rpos
  -- the uniform Taylor expansion of `∂_R² F` at order `M`
  have an2 := radialPartial_iterate_analytic analytic 2
  have per2 : ∀ p : ℝ × ℝ, (radialPartial^[2] F) (p.1, p.2 + 2 * Real.pi) =
      (radialPartial^[2] F) p := radialPartial_iterate_periodic periodic 2
  have van2 : ∀ d < M, ∀ Θ', (radialPartial^[d] (radialPartial^[2] F)) (0, Θ') = 0 := by
    intro d hd Θ'
    rw [← Function.iterate_add_apply]
    exact vanish (d + 2) (by omega) Θ'
  obtain ⟨K₁, K₁0, T₁⟩ := polar_uniform_taylor an2 R₁pos R₁r per2 M van2
  -- the uniform Taylor expansion of `∂_R F` at order `M + 1`
  have an1 := radialPartial_iterate_analytic analytic 1
  have per1 : ∀ p : ℝ × ℝ, (radialPartial^[1] F) (p.1, p.2 + 2 * Real.pi) =
      (radialPartial^[1] F) p := radialPartial_iterate_periodic periodic 1
  have van1 : ∀ d < M + 1, ∀ Θ', (radialPartial^[d] (radialPartial^[1] F)) (0, Θ') = 0 := by
    intro d hd Θ'
    rw [← Function.iterate_add_apply]
    exact vanish (d + 1) (by omega) Θ'
  obtain ⟨K₂, K₂0, T₂⟩ := polar_uniform_taylor an1 R₁pos R₁r per1 (M + 1) van1
  -- the uniform Taylor expansion of `∂_Θ² F` at order `M + 2`
  have anΘ := angularPartial_analytic (angularPartial_analytic analytic)
  have perΘ : ∀ p : ℝ × ℝ, angularPartial (angularPartial F) (p.1, p.2 + 2 * Real.pi) =
      angularPartial (angularPartial F) p := fun p =>
    angularPartial_periodic (fun q => angularPartial_periodic periodic q) p
  have vanΘ := (angular_jets_vanish rpos analytic vanish).2
  obtain ⟨K₃, K₃0, T₃⟩ := polar_uniform_taylor anΘ R₁pos R₁r perΘ (M + 2) vanΘ
  -- the leading coefficients
  have j2 : (radialPartial^[M] (radialPartial^[2] F)) (0, Θ) = (radialPartial^[M + 2] F) (0, Θ) := by
    rw [← Function.iterate_add_apply]
  have j1 : (radialPartial^[M + 1] (radialPartial^[1] F)) (0, Θ) =
      (radialPartial^[M + 2] F) (0, Θ) := by
    rw [← Function.iterate_add_apply]
  have jΘ : (radialPartial^[M + 2] (angularPartial (angularPartial F))) (0, Θ) =
      angularPartial (angularPartial (radialPartial^[M + 2] F)) (0, Θ) := by
    rw [radialPartial_iterate_angular (angularPartial_analytic analytic) (M + 2) _ (axis Θ)]
    have near : radialPartial^[M + 2] (angularPartial F) =ᶠ[𝓝 ((0:ℝ), Θ)]
        angularPartial (radialPartial^[M + 2] F) := by
      filter_upwards [(polarStrip_open r).mem_nhds (axis Θ)] with p hp
      exact radialPartial_iterate_angular analytic (M + 2) p hp
    show fderiv ℝ (radialPartial^[M + 2] (angularPartial F)) ((0:ℝ), Θ) ((0:ℝ), (1:ℝ)) =
      fderiv ℝ (angularPartial (radialPartial^[M + 2] F)) ((0:ℝ), Θ) ((0:ℝ), (1:ℝ))
    rw [near.fderiv_eq]
  set J := (radialPartial^[M + 2] F) (0, Θ) with hJ
  set J'' := angularPartial (angularPartial (radialPartial^[M + 2] F)) (0, Θ) with hJ''
  have f1 := factorial_succ_real M
  have f2 := factorial_succ_succ_real M
  have fpos : (0:ℝ) < (M ! : ℝ) := by exact_mod_cast Nat.factorial_pos M
  -- the combined estimate
  have key : ∀ R ∈ Ioo 0 R₁, |J'' + (((M + 2 : ℕ) : ℝ)) ^ 2 * J| ≤
      (((M + 2)! : ℕ) : ℝ) * (K + K₁ + K₂ + K₃) * R := by
    intro R hR
    have Rpos : 0 < R := hR.1
    have hRI : R ∈ Icc 0 R₁ := ⟨hR.1.le, hR.2.le⟩
    have t1 := T₁ R hRI Θ
    have t2 := T₂ R hRI Θ
    have t3 := T₃ R hRI Θ
    have lap := laplacian R ⟨hR.1, hR.2.trans R₁R₂⟩ Θ
    rw [j2] at t1
    rw [j1] at t2
    rw [jΘ] at t3
    change |radialPartial (radialPartial F) (R, Θ) - _| ≤ _ at t1
    change |radialPartial F (R, Θ) - _| ≤ _ at t2
    set A := radialPartial (radialPartial F) (R, Θ) with hA
    set B := radialPartial F (R, Θ) with hB
    set Cc := angularPartial (angularPartial F) (R, Θ) with hC
    have E : R ^ 2 * A + R * B + Cc -
        R ^ (M + 2) / (((M + 2)! : ℕ) : ℝ) * (J'' + (((M + 2 : ℕ) : ℝ)) ^ 2 * J) =
        R ^ 2 * (A - R ^ M / (M ! : ℝ) * J) +
          R * (B - R ^ (M + 1) / (((M + 1)! : ℕ) : ℝ) * J) +
          (Cc - R ^ (M + 2) / (((M + 2)! : ℕ) : ℝ) * J'') := by
      rw [f1, f2]
      push_cast
      field_simp
      ring
    have h1 : |R ^ 2 * (A - R ^ M / (M ! : ℝ) * J)| ≤ K₁ * R ^ (M + 3) := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < R ^ 2)]
      calc R ^ 2 * |A - R ^ M / (M ! : ℝ) * J| ≤ R ^ 2 * (K₁ * R ^ (M + 1)) :=
            mul_le_mul_of_nonneg_left t1 (by positivity)
        _ = K₁ * R ^ (M + 3) := by ring
    have h2 : |R * (B - R ^ (M + 1) / (((M + 1)! : ℕ) : ℝ) * J)| ≤ K₂ * R ^ (M + 3) := by
      rw [abs_mul, abs_of_pos Rpos]
      calc R * |B - R ^ (M + 1) / (((M + 1)! : ℕ) : ℝ) * J| ≤ R * (K₂ * R ^ (M + 1 + 1)) :=
            mul_le_mul_of_nonneg_left t2 Rpos.le
        _ = K₂ * R ^ (M + 3) := by ring
    have h3 : |Cc - R ^ (M + 2) / (((M + 2)! : ℕ) : ℝ) * J''| ≤ K₃ * R ^ (M + 3) := t3
    have h0 : |R ^ 2 * A + R * B + Cc| ≤ K * R ^ (M + 3) := lap
    have total : |R ^ (M + 2) / (((M + 2)! : ℕ) : ℝ) * (J'' + (((M + 2 : ℕ) : ℝ)) ^ 2 * J)| ≤
        (K + K₁ + K₂ + K₃) * R ^ (M + 3) := by
      have e0 := abs_le.mp h0
      have e1 := abs_le.mp h1
      have e2 := abs_le.mp h2
      have e3 := abs_le.mp h3
      rw [abs_le]
      constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, E]
    have fpos2 : (0:ℝ) < (((M + 2)! : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos (M + 2)
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < R ^ (M + 2)),
      abs_of_pos fpos2] at total
    have hRM : (0:ℝ) < R ^ (M + 2) := by positivity
    have step : R ^ (M + 2) * |J'' + (((M + 2 : ℕ) : ℝ)) ^ 2 * J| ≤
        R ^ (M + 2) * ((((M + 2)! : ℕ) : ℝ) * (K + K₁ + K₂ + K₃) * R) := by
      calc R ^ (M + 2) * |J'' + (((M + 2 : ℕ) : ℝ)) ^ 2 * J| =
            (((M + 2)! : ℕ) : ℝ) * (R ^ (M + 2) / (((M + 2)! : ℕ) : ℝ) *
              |J'' + (((M + 2 : ℕ) : ℝ)) ^ 2 * J|) := by
            field_simp
        _ ≤ (((M + 2)! : ℕ) : ℝ) * ((K + K₁ + K₂ + K₃) * R ^ (M + 3)) :=
            mul_le_mul_of_nonneg_left total fpos2.le
        _ = R ^ (M + 2) * ((((M + 2)! : ℕ) : ℝ) * (K + K₁ + K₂ + K₃) * R) := by ring
    exact le_of_mul_le_mul_left step hRM
  exact eq_zero_of_abs_le_mul_small R₁pos key

/-- **The leading polar coefficient is a nonzero harmonic mode.** -/
theorem polar_leading_profile_mode {F : ℝ × ℝ → ℝ} {r : ℝ} (rpos : 0 < r)
    (analytic : AnalyticOnNhd ℝ F (polarStrip r))
    (periodic : ∀ p : ℝ × ℝ, F (p.1, p.2 + 2 * Real.pi) = F p) {N : ℕ} (N2 : 2 ≤ N)
    (vanish : ∀ d < N, ∀ Θ, (radialPartial^[d] F) (0, Θ) = 0)
    (nonzero : ∃ Θ, (radialPartial^[N] F) (0, Θ) ≠ 0)
    {K R₂ : ℝ} (R₂pos : 0 < R₂)
    (laplacian : ∀ R ∈ Ioo 0 R₂, ∀ Θ : ℝ,
      |R ^ 2 * radialPartial (radialPartial F) (R, Θ) + R * radialPartial F (R, Θ) +
        angularPartial (angularPartial F) (R, Θ)| ≤ K * R ^ (N + 1)) :
    ∃ c' : ℂ, c' ≠ 0 ∧
      ∀ Θ, (radialPartial^[N] F) (0, Θ) / (N ! : ℝ) = (c' * exp ((N : ℂ) * Θ * I)).re := by
  set J := radialPartial^[N] F with hJ
  have anJ : AnalyticOnNhd ℝ J (polarStrip r) := radialPartial_iterate_analytic analytic N
  have axis : ∀ Θ' : ℝ, ((0:ℝ), Θ') ∈ polarStrip r := fun Θ' => by
    change |(0:ℝ)| < r
    simpa using rpos
  set P : ℝ → ℝ := fun Θ => J (0, Θ) / (N ! : ℝ) with hP
  set P' : ℝ → ℝ := fun Θ => angularPartial J (0, Θ) / (N ! : ℝ) with hP'
  set P'' : ℝ → ℝ := fun Θ => angularPartial (angularPartial J) (0, Θ) / (N ! : ℝ) with hP''
  have d1 : ∀ Θ, HasDerivAt P (P' Θ) Θ := fun Θ =>
    (angular_hasDerivAt (p := ((0:ℝ), Θ)) ((anJ _ (axis Θ)).differentiableAt)).div_const _
  have d2 : ∀ Θ, HasDerivAt P' (P'' Θ) Θ := fun Θ =>
    (angular_hasDerivAt (p := ((0:ℝ), Θ))
      ((angularPartial_analytic anJ _ (axis Θ)).differentiableAt)).div_const _
  have ode : ∀ Θ, P'' Θ + (N : ℝ) ^ 2 * P Θ = 0 := by
    intro Θ
    have h := polar_leading_profile_ode rpos analytic periodic N2 vanish R₂pos laplacian Θ
    show angularPartial (angularPartial J) (0, Θ) / (N ! : ℝ) +
      (N : ℝ) ^ 2 * (J (0, Θ) / (N ! : ℝ)) = 0
    rw [mul_div_assoc', ← add_div, h, zero_div]
  have mode := harmonic_profile_mode (by omega) d1 d2 ode
  refine ⟨(P 0 : ℂ) - ((P' 0 / N : ℝ) : ℂ) * I, ?_, mode⟩
  intro hc
  obtain ⟨Θ, hΘ⟩ := nonzero
  have h := mode Θ
  rw [hc, zero_mul, zero_re] at h
  have fpos : (0:ℝ) < (N ! : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have : J (0, Θ) / (N ! : ℝ) = 0 := h
  rw [div_eq_zero_iff] at this
  rcases this with h0 | h0
  · exact hΘ h0
  · exact fpos.ne' h0

end TwoAxisHelicoid.TI

#print axioms TwoAxisHelicoid.TI.eq_zero_of_abs_le_mul_small
#print axioms TwoAxisHelicoid.TI.polar_leading_profile_ode
#print axioms TwoAxisHelicoid.TI.polar_leading_profile_mode
