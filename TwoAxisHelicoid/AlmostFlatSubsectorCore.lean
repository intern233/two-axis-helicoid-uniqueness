import TwoAxisHelicoid.AlmostFlatSubsectorCoreSelect
import TwoAxisHelicoid.AlmostFlatSubsectorNormalDecay
import TwoAxisHelicoid.AlmostFlatSubsectorNormalTurning
import TwoAxisHelicoid.AlmostFlatSubsectorRaySheetFrame

/-!
# CM I §II.1, Package A9: proof of `AlmostFlatSectorStatement`

This module assembles the entire surface-free core (steps T1–T9 of CM I
Corollary II.1.23) into the existence theorem `almost_flat_sector_statement_exists`:
for every `ω₀ > 8`, `ε > 0`, `N : ℕ`, `c ≥ 1/2`, `Λ > 0`, `K₀ : ℝ`, `Cs : ℝ`, the
explicit constants `m₁ = almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs` and
`Ω₁ = almostFlatCoreOmega ω₀ ε N Λ K₀ Cs` satisfy `0 < m₁`, `12 < Ω₁` and
`AlmostFlatSectorStatement ω₀ ε N c Λ K₀ Cs m₁ Ω₁`.

Pipeline:
* T1–T5 (`almost_flat_core_subsector_select`): Lemma II.1.1 with `Ω = Ω₁ / 32`,
  pigeonholing over `n` five-subarc blocks, lateral margins `≥ r₁`, prescribed level
  turning `2π(N + 2)` at `t₀ = Ω₁ r₁ / 16`, level length `≤ 4π(N + 2) t₀`, and
  box total curvature `≤ C_sel / M < smallMassThreshold`;
* T6 (`almost_flat_normal_decay_linear`): quantitative Choi–Schoen on parameter box
  surfaces yields `z.re * κ(z) ≤ A` on `[t₀, t₁] × [s₀, s₁]`, `t₁ = 3 ω₀ Ω₁ r₁`;
* T7 (`almost_flat_fermi_normal_oscillation` + `almost_flat_normal_base_frame`):
  normal oscillation `≤ δ = A (4π(N + 2) + 2 log(48 ω₀))` about the base Fermi frame;
* T8 (`almost_flat_fermi_level_turning` + `almost_flat_fermi_ray_displacement`):
  continuous angle lift `β` with ray deviation `≤ η = A log(48 ω₀) + δ² ≤ 1/10`,
  turning `β(s₁) - β(s₀) ≥ 2πN + 2`, base disk bound `Ω₁ r₁ / 8`, and curvature bound;
* T9 (`almost_flat_ray_sheet_frame_graph`): planar ray-sheet graph produces the
  `N`-valued `AlmostFlatMultigraph` in the exact conclusion format of
  `AlmostFlatSectorStatement`.

Neither `ε < 1` nor `0 ≤ K₀` nor `0 ≤ Cs` is required (using `max K₀ 0`, `max Cs 0`
and `δ ≤ ε / (1 + ε)`), so the core discharges both CM I Cor II.1.23 and CM I
Cor II.1.34 without artificial parameter restrictions.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix MeasureTheory
open scoped ContDiff Interval Topology

/-- Bounding the horizontal projection of `X z` along a ray from the base curve `{t = 0}`. -/
private theorem almost_flat_core_projection_bound {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R r₁ : ℝ} (fermi : AlmostFlatFermiSurface X J W L R)
    {u₁ u₂ : Fin 3 → ℝ} (hu₁ : u₁ ⬝ᵥ u₁ = 1) (hu₂ : u₂ ⬝ᵥ u₂ = 1) (hu₁₂ : u₁ ⬝ᵥ u₂ = 0)
    (base : ∀ s ∈ Icc 0 L, ‖coordinateToEuclidean (X (polarParameterCLM (0, s)))‖ ≤ 2 * r₁)
    {z : ℂ} (hz : z ∈ almostFlatClosedStrip L R) :
    ‖((X z ⬝ᵥ u₁ : ℝ) : ℂ) + ((X z ⬝ᵥ u₂ : ℝ) : ℂ) * I‖ ≤ z.re + 2 * r₁ := by
  have hproj : ‖((X z ⬝ᵥ u₁ : ℝ) : ℂ) + ((X z ⬝ᵥ u₂ : ℝ) : ℂ) * I‖ ≤
      ‖coordinateToEuclidean (X z)‖ := by
    rw [← almost_flat_normal_projection_apply u₁ u₂ (X z)]
    exact almost_flat_normal_projection_norm_le hu₁ hu₂ hu₁₂ (X z)
  have hzEq : polarParameterCLM (z.re, z.im) = z :=
    Complex.ext (polarParameterCLM_re z.re z.im) (polarParameterCLM_im z.re z.im)
  have hray := almost_flat_fermi_ray_displacement fermi (s := z.im) (t₁ := 0) (t₂ := z.re) hz.1
    (fun τ hτ => fermi.closed (polarParameterCLM_mem_closedStrip
      ⟨hτ.1, hτ.2.trans hz.2.1⟩ ⟨hz.2.2.1, hz.2.2.2⟩))
  rw [hzEq, sub_zero] at hray
  have hbase := base z.im ⟨hz.2.2.1, hz.2.2.2⟩
  have htri : ‖coordinateToEuclidean (X z)‖ ≤
      ‖coordinateToEuclidean (X z - X (polarParameterCLM (0, z.im)))‖ +
        ‖coordinateToEuclidean (X (polarParameterCLM (0, z.im)))‖ := by
    have hsum : coordinateToEuclidean (X z) =
        coordinateToEuclidean (X z - X (polarParameterCLM (0, z.im))) +
          coordinateToEuclidean (X (polarParameterCLM (0, z.im))) := by
      rw [← map_add, sub_add_cancel]
    rw [hsum]
    exact norm_add_le _ _
  linarith only [hproj, hray, hbase, htri]

/-- **A9, core assembly with explicit constants**: `AlmostFlatSectorStatement` holds for
`m₁ = almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs` and
`Ω₁ = almostFlatCoreOmega ω₀ ε N Λ K₀ Cs`. -/
theorem almost_flat_sector_statement_explicit {ω₀ ε : ℝ} (hω : 8 < ω₀) (hε : 0 < ε)
    (N : ℕ) {c Λ K₀ Cs : ℝ} (hc : 1 / 2 ≤ c) (hΛ : 0 < Λ) :
    AlmostFlatSectorStatement ω₀ ε N c Λ K₀ Cs
      (almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs)
      (almostFlatCoreOmega ω₀ ε N Λ K₀ Cs) := by
  intro X J W r₁ L hr hL fermi lengthEq kg turning base potential stable
  set Ω₁ := almostFlatCoreOmega ω₀ ε N Λ K₀ Cs with hΩ₁def
  set M := almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs with hMdef
  set Csel := almostFlatCoreSelectConstant N Λ K₀ Cs with hCseldef
  set Kosc := almostFlatCoreOscFactor ω₀ N with hKoscdef
  have hΩ₁ : 128 ≤ Ω₁ := almost_flat_core_omega_ge ω₀ ε N Λ K₀ Cs
  have hΩpos : 0 < Ω₁ := by linarith only [hΩ₁]
  have hωpos : 0 < ω₀ := by linarith only [hω]
  have hM2 : 2 ≤ M := almost_flat_core_log_scale_ge_two ω₀ ε N Λ K₀ Cs
  have hMpos : 0 < M := by linarith only [hM2]
  have hCsel0 : 0 ≤ Csel := almost_flat_core_select_constant_nonneg N hΛ K₀ Cs
  have hth : 0 < smallMassThreshold := smallMassThreshold_pos
  have hKosc24 : 24 < Kosc := almost_flat_core_osc_factor_gt_24 hω N
  have hKoscPos : 0 < Kosc := by linarith only [hKosc24]
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  -- Steps T1–T5: select the almost flat subsector
  obtain ⟨a₀, s₀, s₁, b₀, h0a, has₀, hs₀s₁, hs₁b, hbL, hleft, hright, hcurv, hlen_t₀, hTC⟩ :=
    almost_flat_core_subsector_select (ε := ε) hω N hc hΛ fermi.smoothJ fermi.positiveJ hr hL
      lengthEq kg turning potential stable
  set t₀ := Ω₁ * r₁ / 16 with ht₀
  set t₁ := 3 * ω₀ * Ω₁ * r₁ with ht₁
  set aBox := Ω₁ * r₁ / 32 with haBox
  set bBox := 32 / 3 * ω₀ * Ω₁ * r₁ with hbBox
  set R := Ω₁ ^ 2 * ω₀ * r₁ with hR
  have hΩr : 0 < Ω₁ * r₁ := mul_pos hΩpos hr
  have hωΩr : 0 < ω₀ * Ω₁ * r₁ := mul_pos (mul_pos hωpos hΩpos) hr
  have ht₀pos : 0 < t₀ := by rw [ht₀]; positivity
  have ht₀t₁ : t₀ ≤ t₁ := by
    rw [ht₀, ht₁]
    have h1 : (1 / 16 : ℝ) ≤ 3 * ω₀ := by linarith only [hω]
    calc Ω₁ * r₁ / 16 = (1 / 16 : ℝ) * (Ω₁ * r₁) := by ring
      _ ≤ (3 * ω₀) * (Ω₁ * r₁) := mul_le_mul_of_nonneg_right h1 hΩr.le
      _ = 3 * ω₀ * Ω₁ * r₁ := by ring
  have ht₁R : t₁ ≤ R := by
    rw [ht₁, hR]
    have h1 : (3 : ℝ) ≤ Ω₁ := by linarith only [hΩ₁]
    calc 3 * ω₀ * Ω₁ * r₁ = 3 * (ω₀ * Ω₁ * r₁) := by ring
      _ ≤ Ω₁ * (ω₀ * Ω₁ * r₁) := mul_le_mul_of_nonneg_right h1 hωΩr.le
      _ = Ω₁ ^ 2 * ω₀ * r₁ := by ring
  have hbBoxR : bBox < R := by
    rw [hbBox, hR]
    have h1 : (32 / 3 : ℝ) < Ω₁ := by linarith only [hΩ₁]
    calc 32 / 3 * ω₀ * Ω₁ * r₁ = (32 / 3 : ℝ) * (ω₀ * Ω₁ * r₁) := by ring
      _ < Ω₁ * (ω₀ * Ω₁ * r₁) := mul_lt_mul_of_pos_right h1 hωΩr
      _ = Ω₁ ^ 2 * ω₀ * r₁ := by ring
  have h2r_t₀ : 2 * r₁ ≤ t₀ := by
    rw [ht₀]
    nlinarith only [hΩ₁, hr]
  have hboxClosed : Icc t₀ t₁ ×ℂ Icc s₀ s₁ ⊆ almostFlatClosedStrip L R := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    exact ⟨ht₀pos.le.trans hz.1.1, hz.1.2.trans ht₁R, (h0a.trans has₀).le.trans hz.2.1,
      hz.2.2.trans (hs₁b.trans hbL).le⟩
  have hinW : Icc t₀ t₁ ×ℂ Icc s₀ s₁ ⊆ W := hboxClosed.trans fermi.closed
  -- Step T6: quantitative Choi–Schoen decay on `[t₀, t₁] × [s₀, s₁]`
  set A := 8 * Real.sqrt (Csel / (M * smallMassThreshold)) with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hTCsmall : almostFlatTotalCurvature J aBox bBox a₀ b₀ < smallMassThreshold :=
    hTC.trans_lt (almost_flat_core_mass_small ω₀ ε N hΛ K₀ Cs)
  have hslice := almost_flat_slice_continuous fermi.smoothJ.continuous 0
  have hdecay : ∀ z ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁, z.re * chartCurvatureScale X z ≤ A := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have htz : 0 < z.re := ht₀pos.trans_le hz.1.1
    have hleftZ : r₁ ≤ almostFlatLevelLength J a₀ z.im 0 := by
      have hsplit : almostFlatLevelLength J a₀ z.im 0 =
          almostFlatLevelLength J a₀ s₀ 0 + almostFlatLevelLength J s₀ z.im 0 := by
        unfold almostFlatLevelLength
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hslice.intervalIntegrable a₀ s₀) (hslice.intervalIntegrable s₀ z.im)).symm
      have hnn := almost_flat_level_length_nonneg fermi.positiveJ hz.2.1 0
      linarith only [hsplit, hleft, hnn]
    have hrightZ : r₁ ≤ almostFlatLevelLength J z.im b₀ 0 := by
      have hsplit : almostFlatLevelLength J z.im b₀ 0 =
          almostFlatLevelLength J z.im s₁ 0 + almostFlatLevelLength J s₁ b₀ 0 := by
        unfold almostFlatLevelLength
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hslice.intervalIntegrable z.im s₁) (hslice.intervalIntegrable s₁ b₀)).symm
      have hnn := almost_flat_level_length_nonneg fermi.positiveJ hz.2.2 0
      linarith only [hsplit, hright, hnn]
    have hlin := almost_flat_normal_decay_linear fermi hr kg htz (by rw [haBox]; positivity)
      (by rw [haBox]; linarith only [ht₀, hz.1.1, hΩr])
      (by rw [hbBox]; linarith only [ht₁, hz.1.2, hωΩr]) hbBoxR h0a hbL
      hleftZ hrightZ hTCsmall
    have hdiv : almostFlatTotalCurvature J aBox bBox a₀ b₀ / smallMassThreshold ≤
        Csel / (M * smallMassThreshold) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hTC hth.le
    exact hlin.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by norm_num))
  -- Step T7: normal oscillation and base Fermi frame
  set δ := A * Kosc with hδdef
  have hδ0 : 0 ≤ δ := mul_nonneg hA0 hKoscPos.le
  have hδ_le : δ ≤ almostFlatCoreTarget ε N := almost_flat_core_oscillation_le hω hε N hΛ K₀ Cs
  have hδ_20 : δ ≤ 1 / 20 := hδ_le.trans (almost_flat_core_target_le_one_twenty ε N)
  have hδ_half : δ ≤ 1 / 2 := by linarith only [hδ_20]
  have hδ_lt1 : δ < 1 := by linarith only [hδ_20]
  have hδ_turn : δ ≤ 1 / (4 * Real.pi * ((N : ℝ) + 2)) :=
    hδ_le.trans (almost_flat_core_target_le_turn ε N)
  have hδ_slope : δ ≤ ε / (1 + ε) := hδ_le.trans (almost_flat_core_target_le_slope ε N)
  have hratio : t₁ / t₀ = 48 * ω₀ := by
    rw [ht₁, ht₀]
    field_simp [hΩpos.ne', hr.ne']
    ring
  have hosc := almost_flat_fermi_normal_oscillation fermi ht₀pos hinW hdecay hlen_t₀
  set z₀ := polarParameterCLM (t₀, s₀) with hz₀def
  have hz₀box : z₀ ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁ := by
    rw [Complex.mem_reProdIm, hz₀def, polarParameterCLM_re, polarParameterCLM_im]
    exact ⟨⟨le_rfl, ht₀t₁⟩, ⟨le_rfl, hs₀s₁.le⟩⟩
  obtain ⟨hu₁, hu₂, hu₁₂, hcross⟩ := almost_flat_normal_base_frame fermi (hinW hz₀box)
  set u₁ := fderiv ℝ X z₀ 1
  set u₂ := (J z₀)⁻¹ • fderiv ℝ X z₀ I
  have hnormalBox : ∀ z ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁,
      ‖euclideanUnitChartNormal X z - coordinateToEuclidean (u₁ ⨯₃ u₂)‖ ≤ δ := by
    intro z hz
    rw [hcross]
    have h := hosc z hz z₀ hz₀box
    rw [hratio] at h
    exact h
  -- Step T8: turning lift along `{t = t₀}`
  have hconvex_t₀ : ∀ s ∈ Icc s₀ s₁, 0 ≤ radialPartial J (polarParameterCLM (t₀, s)) := by
    intro s hs
    have hsL : s ∈ Icc 0 L := ⟨(h0a.trans has₀).le.trans hs.1, hs.2.trans (hs₁b.trans hbL).le⟩
    have hnonnegRay : ∀ τ ∈ Ioo 0 R, 0 ≤ almostFlatPotential J (polarParameterCLM (τ, s)) := by
      intro τ hτ
      exact (potential (polarParameterCLM (τ, s)) (by
        simp only [almostFlatStrip, mem_ofPred_eq, polarParameterCLM_re, polarParameterCLM_im]
        exact ⟨hτ.1, hτ.2, (h0a.trans has₀).trans_le hs.1, hs.2.trans_lt (hs₁b.trans hbL)⟩)).1
    have hray := (almost_flat_ray_lower fermi.smoothJ fermi.positiveJ hnonnegRay t₀
      ⟨ht₀pos.le, ht₀t₁.trans ht₁R⟩).2
    have hkg0 := kg s hsL
    have hJ0 := fermi.positiveJ (polarParameterCLM (0, s))
    nlinarith only [hray, hkg0, hJ0, hr]
  obtain ⟨β, hβcont, hβray, hβturn⟩ := almost_flat_fermi_level_turning fermi hu₁ hu₂ hu₁₂
    ht₀pos ht₀t₁ hs₀s₁.le hδ0 hδ_half hinW
    (fun s hs => hnormalBox (polarParameterCLM (t₀, s)) (by
      rw [Complex.mem_reProdIm, polarParameterCLM_re, polarParameterCLM_im]
      exact ⟨⟨le_rfl, ht₀t₁⟩, hs⟩))
    hconvex_t₀ hdecay
  -- Ray deviation bound `η`
  set η := A * Real.log (48 * ω₀) + δ ^ 2 with hηdef
  have hlogPos : 0 < Real.log (48 * ω₀) := Real.log_pos (by linarith only [hω])
  have hlogLe : Real.log (48 * ω₀) ≤ Kosc := by
    rw [hKoscdef, almostFlatCoreOscFactor]
    have hpos : (0 : ℝ) < 4 * Real.pi * ((N : ℝ) + 2) := by positivity
    linarith only [hpos, hlogPos]
  have hηSmall : η ≤ 1 / 10 := by
    have hAlog : A * Real.log (48 * ω₀) ≤ δ := by
      rw [hδdef]
      exact mul_le_mul_of_nonneg_left hlogLe hA0
    rw [hηdef]
    nlinarith only [hAlog, hδ0, hδ_20]
  have hrayGraph : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁,
      ‖((fderiv ℝ X (polarParameterCLM (t, s)) 1 ⬝ᵥ u₁ : ℝ) : ℂ) +
          ((fderiv ℝ X (polarParameterCLM (t, s)) 1 ⬝ᵥ u₂ : ℝ) : ℂ) * I -
        Complex.exp ((β s : ℂ) * I)‖ ≤ η := by
    intro t ht s hs
    have h := hβray t ht s hs
    rw [almost_flat_normal_projection_apply] at h
    have hlogMono : Real.log (t / t₀) ≤ Real.log (48 * ω₀) := by
      rw [← hratio]
      exact Real.log_le_log (div_pos (ht₀pos.trans_le ht.1) ht₀pos)
        (div_le_div_of_nonneg_right ht.2 ht₀pos.le)
    have hstep := mul_le_mul_of_nonneg_left hlogMono hA0
    linarith only [h, hstep, hηdef]
  -- Slope, turning, base disk and curvature bounds
  have hslope : δ ^ 2 * (1 + ε ^ 2) ≤ ε ^ 2 := by
    have h1 : δ ^ 2 ≤ (ε / (1 + ε)) ^ 2 := pow_le_pow_left₀ hδ0 hδ_slope 2
    have h2 : (ε / (1 + ε)) ^ 2 * (1 + ε ^ 2) ≤ ε ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (1 + ε) ^ 2)]
      nlinarith only [hε, sq_nonneg ε]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  have hturnGraph : β s₀ + 2 * Real.pi * (N : ℝ) + 2 ≤ β s₁ := by
    have hlenRatio : (A / t₀) * almostFlatLevelLength J s₀ s₁ t₀ ≤ δ := by
      have h1 : (A / t₀) * almostFlatLevelLength J s₀ s₁ t₀ ≤
          (A / t₀) * (4 * Real.pi * ((N : ℝ) + 2) * t₀) :=
        mul_le_mul_of_nonneg_left hlen_t₀ (div_nonneg hA0 ht₀pos.le)
      have h2 : (A / t₀) * (4 * Real.pi * ((N : ℝ) + 2) * t₀) =
          A * (4 * Real.pi * ((N : ℝ) + 2)) := by
        field_simp [ht₀pos.ne']
      have h3 : A * (4 * Real.pi * ((N : ℝ) + 2)) ≤ A * Kosc :=
        mul_le_mul_of_nonneg_left (almost_flat_core_osc_factor_gt hω N).le hA0
      linarith only [h1, h2, h3, hδdef]
    have hδN : 4 * Real.pi * ((N : ℝ) + 2) * δ ≤ 1 := by
      have hpos : (0 : ℝ) < 4 * Real.pi * ((N : ℝ) + 2) := by positivity
      have hmul := (le_div_iff₀ hpos).mp hδ_turn
      linarith only [hmul]
    have h2δlen : 2 * δ * (A / t₀) * almostFlatLevelLength J s₀ s₁ t₀ ≤ 2 * δ ^ 2 := by
      have e : 2 * δ * (A / t₀) * almostFlatLevelLength J s₀ s₁ t₀ =
          2 * δ * ((A / t₀) * almostFlatLevelLength J s₀ s₁ t₀) := by ring
      rw [e]
      nlinarith only [hlenRatio, hδ0]
    rw [hcurv] at hβturn
    have hexp : (1 - 2 * δ) * (2 * Real.pi * ((N : ℝ) + 2)) =
        2 * Real.pi * (N : ℝ) + 4 * Real.pi - 4 * Real.pi * ((N : ℝ) + 2) * δ := by ring
    rw [hexp] at hβturn
    nlinarith only [hβturn, hδN, h2δlen, hδ0, hδ_20, hpi3]
  have hbaseGraph : ∀ s ∈ Icc s₀ s₁,
      ‖((X (polarParameterCLM (t₀, s)) ⬝ᵥ u₁ : ℝ) : ℂ) +
        ((X (polarParameterCLM (t₀, s)) ⬝ᵥ u₂ : ℝ) : ℂ) * I‖ ≤ Ω₁ * r₁ / 8 := by
    intro s hs
    have hmem : polarParameterCLM (t₀, s) ∈ almostFlatClosedStrip L R :=
      hboxClosed (by
        rw [Complex.mem_reProdIm, polarParameterCLM_re, polarParameterCLM_im]
        exact ⟨⟨le_rfl, ht₀t₁⟩, hs⟩)
    have hb := almost_flat_core_projection_bound fermi hu₁ hu₂ hu₁₂ base hmem
    rw [polarParameterCLM_re] at hb
    linarith only [hb, h2r_t₀, ht₀]
  have hcurvGraph : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
      Real.sqrt 2 * chartCurvatureScale X z *
        ‖((X z ⬝ᵥ u₁ : ℝ) : ℂ) + ((X z ⬝ᵥ u₂ : ℝ) : ℂ) * I‖ ≤ ε := by
    intro z hz
    have hzBox : z ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁ := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩
    have hproj := almost_flat_core_projection_bound fermi hu₁ hu₂ hu₁₂ base (hboxClosed hzBox)
    have h2z : z.re + 2 * r₁ ≤ 2 * z.re := by linarith only [hz.1, h2r_t₀]
    have hκ0 := almost_flat_normal_scale_nonneg X z
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hstep1 : Real.sqrt 2 * chartCurvatureScale X z *
        ‖((X z ⬝ᵥ u₁ : ℝ) : ℂ) + ((X z ⬝ᵥ u₂ : ℝ) : ℂ) * I‖ ≤
        2 * Real.sqrt 2 * (z.re * chartCurvatureScale X z) :=
      (mul_le_mul_of_nonneg_left (hproj.trans h2z) (by positivity)).trans_eq (by ring)
    have hstep2 : 2 * Real.sqrt 2 * (z.re * chartCurvatureScale X z) ≤ 2 * Real.sqrt 2 * A :=
      mul_le_mul_of_nonneg_left (hdecay z hzBox) (by positivity)
    have hstep3 : 2 * Real.sqrt 2 * A ≤ δ := by
      rw [hδdef]
      nlinarith only [hsq2, hKosc24, hA0]
    have hδε : δ ≤ ε :=
      hδ_slope.trans (div_le_self hε.le (by linarith only [hε]))
    linarith only [hstep1, hstep2, hstep3, hδε]
  -- Step T9: planar ray-sheet graph
  have houter : 2 * ω₀ * Ω₁ * r₁ ≤ (t₁ - t₀) * (1 - η) - Ω₁ * r₁ / 8 := by
    have hdt : 0 ≤ t₁ - t₀ := by linarith only [ht₀t₁]
    have hprod : (t₁ - t₀) * (9 / 10) ≤ (t₁ - t₀) * (1 - η) :=
      mul_le_mul_of_nonneg_left (by linarith only [hηSmall]) hdt
    have hexcess : 0 ≤ (7 / 10 * ω₀ - 29 / 160) * (Ω₁ * r₁) :=
      mul_nonneg (by linarith only [hω]) hΩr.le
    have hid : (t₁ - t₀) * (9 / 10) - Ω₁ * r₁ / 8 - 2 * ω₀ * Ω₁ * r₁ =
        (7 / 10 * ω₀ - 29 / 160) * (Ω₁ * r₁) := by
      rw [ht₁, ht₀]
      ring
    linarith only [hprod, hexcess, hid]
  have hwide : Ω₁ * r₁ / 2 < 2 * ω₀ * Ω₁ * r₁ := by
    nlinarith only [hω, hΩr]
  exact almost_flat_ray_sheet_frame_graph fermi hu₁ hu₂ hu₁₂
    (fun z hz => hnormalBox z (by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩))
    hδ_lt1 hslope hβcont hrayGraph hbaseGraph hηSmall hs₀s₁ hcurvGraph hturnGraph
    hΩr ht₀pos.le le_rfl ht₁R (h0a.trans has₀).le (hs₁b.trans hbL).le houter hwide

/-- **A9, main theorem**: existence of `m₁ > 0`, `Ω₁ > 12` satisfying the surface-free
core statement `AlmostFlatSectorStatement ω₀ ε N c Λ K₀ Cs m₁ Ω₁`. -/
theorem almost_flat_sector_statement_exists {ω₀ ε : ℝ} (hω : 8 < ω₀) (hε : 0 < ε)
    (N : ℕ) {c Λ K₀ Cs : ℝ} (hc : 1 / 2 ≤ c) (hΛ : 0 < Λ) :
    ∃ m₁ : ℕ, ∃ Ω₁ : ℝ, 0 < m₁ ∧ 12 < Ω₁ ∧
      AlmostFlatSectorStatement ω₀ ε N c Λ K₀ Cs m₁ Ω₁ :=
  ⟨almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs, almostFlatCoreOmega ω₀ ε N Λ K₀ Cs,
    almost_flat_core_multiplicity_pos ω₀ ε N Λ K₀ Cs,
    by linarith only [almost_flat_core_omega_ge ω₀ ε N Λ K₀ Cs],
    almost_flat_sector_statement_explicit hω hε N hc hΛ⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_sector_statement_explicit
#print axioms TwoAxisHelicoid.almost_flat_sector_statement_exists
