import TwoAxisHelicoid.AlmostFlatSubsectorSelection
import TwoAxisHelicoid.SmallMassCurvatureEstimate

/-!
# CM I Cor II.1.23, steps T1–T5 (A9): parameter choices and subsector selection

This module provides the explicit parameters `m₁`, `Ω₁` and the combined selection
step (T1, T2, T4, T5) feeding A6–A8 in the proof of `almost_flat_sector_statement_exists`.

* `almostFlatCoreOmega ω₀ ε N Λ K₀ Cs = 32 exp M` with `M ≥ 2` chosen explicitly
  from the Lemma II.1.1 constants, the Choi–Schoen threshold `smallMassThreshold`,
  the oscillation factor `4π(N + 2) + 2 log(48 ω₀)`, and the target tilt `δ_target`.
* `almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs = K_arc * n` where `K_arc` guarantees
  that `5 * n` sub-arcs of length `4π(N + 2) r₁` fit inside the base curve of length
  `Λ m₁ r₁`, and `n ≥ Ω₁² ω₀ M` guarantees that pigeonholing divides the Lemma II.1.1
  bound down to `C_sel / M`.
* `almost_flat_core_subsector_select`: finds `0 < c < s₀ < s₁ < d < L` with base
  arc-length margins `≥ r₁` on `[c, s₀]` and `[s₁, d]`, prescribed level turning
  `2π(N + 2)` at `t₀ = Ω₁ r₁ / 16`, level length `≤ 4π(N + 2) t₀` at `t₀`, and
  box total curvature `≤ C_sel / M` on `[Ω₁ r₁ / 32, (32/3) ω₀ Ω₁ r₁] × [c, d]`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- Integer factor ensuring `5` base sub-arcs of length `4π(N + 2) r₁` fit in
`Λ K_arc r₁`. -/
def almostFlatCoreArcFactor (N : ℕ) (Λ : ℝ) : ℕ :=
  Nat.ceil (20 * Real.pi * ((N : ℝ) + 2) / Λ) + 1

/-- The `Ω₁`-independent numerator of the pigeonholed total curvature bound
`TC ≤ C_sel / log (Ω₁ / 32)`. -/
def almostFlatCoreSelectConstant (N : ℕ) (Λ K₀ Cs : ℝ) : ℝ :=
  almostFlatSideConstant (max Cs 0) +
    almostFlatLogConstant (max Cs 0) (max K₀ 0 * (3 * Real.pi / Λ)) *
      ((Λ / (3 * Real.pi)) * (almostFlatCoreArcFactor N Λ : ℝ) + 1)

/-- The geometric factor multiplying `A` in the normal oscillation bound (II.1.30),
where `t₁ / t₀ = 48 ω₀` and `ℓ(t₀) ≤ 4π(N + 2) t₀`. -/
def almostFlatCoreOscFactor (ω₀ : ℝ) (N : ℕ) : ℝ :=
  4 * Real.pi * ((N : ℝ) + 2) + 2 * Real.log (48 * ω₀)

/-- The target normal-oscillation bound `δ_target` controlling tilt, slope, ray
straightness, curvature and turning all at once. -/
def almostFlatCoreTarget (ε : ℝ) (N : ℕ) : ℝ :=
  min (min (1 / 20 : ℝ) (1 / (4 * Real.pi * ((N : ℝ) + 2)))) (ε / (1 + ε))

/-- The logarithmic scale `M = log (Ω₁ / 32) ≥ 2`. -/
def almostFlatCoreLogScale (ω₀ ε : ℝ) (N : ℕ) (Λ K₀ Cs : ℝ) : ℝ :=
  max 2 (max (almostFlatCoreSelectConstant N Λ K₀ Cs / smallMassThreshold + 1)
    (64 * almostFlatCoreSelectConstant N Λ K₀ Cs * almostFlatCoreOscFactor ω₀ N ^ 2 /
      (smallMassThreshold * almostFlatCoreTarget ε N ^ 2)))

/-- The explicit constant `Ω₁ = 32 exp M`. -/
def almostFlatCoreOmega (ω₀ ε : ℝ) (N : ℕ) (Λ K₀ Cs : ℝ) : ℝ :=
  32 * Real.exp (almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs)

/-- The number of pigeonhole blocks `n ≥ Ω₁² ω₀ M`. -/
def almostFlatCoreArcCount (ω₀ ε : ℝ) (N : ℕ) (Λ K₀ Cs : ℝ) : ℕ :=
  Nat.ceil (almostFlatCoreOmega ω₀ ε N Λ K₀ Cs ^ 2 * ω₀ *
    almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs) + 1

/-- The explicit multiplicity constant `m₁ = K_arc * n`. -/
def almostFlatCoreMultiplicity (ω₀ ε : ℝ) (N : ℕ) (Λ K₀ Cs : ℝ) : ℕ :=
  almostFlatCoreArcFactor N Λ * almostFlatCoreArcCount ω₀ ε N Λ K₀ Cs

theorem almost_flat_core_arc_factor_pos (N : ℕ) (Λ : ℝ) :
    0 < almostFlatCoreArcFactor N Λ :=
  Nat.succ_pos _

theorem almost_flat_core_arc_factor_bound (N : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    20 * Real.pi * ((N : ℝ) + 2) ≤ Λ * (almostFlatCoreArcFactor N Λ : ℝ) := by
  have hceil : 20 * Real.pi * ((N : ℝ) + 2) / Λ ≤
      (Nat.ceil (20 * Real.pi * ((N : ℝ) + 2) / Λ) : ℝ) := Nat.le_ceil _
  have hcast : (almostFlatCoreArcFactor N Λ : ℝ) =
      (Nat.ceil (20 * Real.pi * ((N : ℝ) + 2) / Λ) : ℝ) + 1 := by
    unfold almostFlatCoreArcFactor
    push_cast
    rfl
  have hle : 20 * Real.pi * ((N : ℝ) + 2) / Λ ≤ (almostFlatCoreArcFactor N Λ : ℝ) := by
    linarith
  exact (div_le_iff₀ hΛ).mp hle |>.trans_eq (mul_comm _ _)

theorem almost_flat_core_select_constant_nonneg (N : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) (K₀ Cs : ℝ) :
    0 ≤ almostFlatCoreSelectConstant N Λ K₀ Cs := by
  unfold almostFlatCoreSelectConstant almostFlatSideConstant almostFlatLogConstant
  have hpi := Real.pi_pos
  have hK : 0 ≤ max K₀ 0 * (3 * Real.pi / Λ) := by positivity
  have hA := almostFlatAreaConstant_nonneg (Cs := max Cs 0) hK
  have hS := almostFlatShift_ge_one (max Cs 0)
  have hB := almostFlatProfileBound_pos
  positivity

theorem almost_flat_core_osc_factor_gt {ω₀ : ℝ} (hω : 8 < ω₀) (N : ℕ) :
    4 * Real.pi * ((N : ℝ) + 2) < almostFlatCoreOscFactor ω₀ N := by
  unfold almostFlatCoreOscFactor
  have hlog : 0 < Real.log (48 * ω₀) := Real.log_pos (by linarith)
  linarith

theorem almost_flat_core_osc_factor_gt_24 {ω₀ : ℝ} (hω : 8 < ω₀) (N : ℕ) :
    24 < almostFlatCoreOscFactor ω₀ N := by
  have h1 := almost_flat_core_osc_factor_gt hω N
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

theorem almost_flat_core_target_pos {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    0 < almostFlatCoreTarget ε N := by
  unfold almostFlatCoreTarget
  have hpi := Real.pi_pos
  refine lt_min (lt_min (by norm_num) ?_) ?_
  · positivity
  · positivity

theorem almost_flat_core_target_le_one_twenty (ε : ℝ) (N : ℕ) :
    almostFlatCoreTarget ε N ≤ 1 / 20 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem almost_flat_core_target_le_turn (ε : ℝ) (N : ℕ) :
    almostFlatCoreTarget ε N ≤ 1 / (4 * Real.pi * ((N : ℝ) + 2)) :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem almost_flat_core_target_le_slope (ε : ℝ) (N : ℕ) :
    almostFlatCoreTarget ε N ≤ ε / (1 + ε) :=
  min_le_right _ _

theorem almost_flat_core_log_scale_ge_two (ω₀ ε : ℝ) (N : ℕ) (Λ K₀ Cs : ℝ) :
    2 ≤ almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs :=
  le_max_left _ _

theorem almost_flat_core_omega_ge (ω₀ ε : ℝ) (N : ℕ) (Λ K₀ Cs : ℝ) :
    128 ≤ almostFlatCoreOmega ω₀ ε N Λ K₀ Cs := by
  unfold almostFlatCoreOmega
  have hM := almost_flat_core_log_scale_ge_two ω₀ ε N Λ K₀ Cs
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have heM : Real.exp 2 ≤ Real.exp (almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs) :=
    Real.exp_le_exp.mpr hM
  linarith

theorem almost_flat_core_omega_log (ω₀ ε : ℝ) (N : ℕ) (Λ K₀ Cs : ℝ) :
    Real.log (almostFlatCoreOmega ω₀ ε N Λ K₀ Cs / 32) =
      almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs := by
  unfold almostFlatCoreOmega
  rw [mul_div_cancel_left₀ _ (by norm_num : (32 : ℝ) ≠ 0), Real.log_exp]

theorem almost_flat_core_arc_count_pos (ω₀ ε : ℝ) (N : ℕ) (Λ K₀ Cs : ℝ) :
    0 < almostFlatCoreArcCount ω₀ ε N Λ K₀ Cs :=
  Nat.succ_pos _

theorem almost_flat_core_arc_count_ge (ω₀ ε : ℝ) (N : ℕ) (Λ K₀ Cs : ℝ) :
    almostFlatCoreOmega ω₀ ε N Λ K₀ Cs ^ 2 * ω₀ * almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs ≤
      (almostFlatCoreArcCount ω₀ ε N Λ K₀ Cs : ℝ) := by
  have hceil := Nat.le_ceil (almostFlatCoreOmega ω₀ ε N Λ K₀ Cs ^ 2 * ω₀ *
    almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs)
  have hcast : (almostFlatCoreArcCount ω₀ ε N Λ K₀ Cs : ℝ) =
      (Nat.ceil (almostFlatCoreOmega ω₀ ε N Λ K₀ Cs ^ 2 * ω₀ *
        almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs) : ℝ) + 1 := by
    unfold almostFlatCoreArcCount
    push_cast
    rfl
  linarith

theorem almost_flat_core_multiplicity_pos (ω₀ ε : ℝ) (N : ℕ) (Λ K₀ Cs : ℝ) :
    0 < almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs :=
  Nat.mul_pos (almost_flat_core_arc_factor_pos N Λ)
    (almost_flat_core_arc_count_pos ω₀ ε N Λ K₀ Cs)

theorem almost_flat_core_mass_small (ω₀ ε : ℝ) (N : ℕ) {Λ : ℝ} (_hΛ : 0 < Λ) (K₀ Cs : ℝ) :
    almostFlatCoreSelectConstant N Λ K₀ Cs / almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs <
      smallMassThreshold := by
  have hM2 := almost_flat_core_log_scale_ge_two ω₀ ε N Λ K₀ Cs
  have hMpos : 0 < almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs := by linarith
  have hbound : almostFlatCoreSelectConstant N Λ K₀ Cs / smallMassThreshold + 1 ≤
      almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hlt : almostFlatCoreSelectConstant N Λ K₀ Cs / smallMassThreshold <
      almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs := by linarith
  rw [div_lt_iff₀ hMpos]
  have hth := smallMassThreshold_pos
  have hmul := (div_lt_iff₀ hth).mp hlt
  linarith

theorem almost_flat_core_oscillation_le {ω₀ ε : ℝ} (hω : 8 < ω₀) (hε : 0 < ε) (N : ℕ)
    {Λ : ℝ} (hΛ : 0 < Λ) (K₀ Cs : ℝ) :
    8 * Real.sqrt (almostFlatCoreSelectConstant N Λ K₀ Cs /
        (almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs * smallMassThreshold)) *
      almostFlatCoreOscFactor ω₀ N ≤ almostFlatCoreTarget ε N := by
  set Csel := almostFlatCoreSelectConstant N Λ K₀ Cs
  set M := almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs
  set Kosc := almostFlatCoreOscFactor ω₀ N
  set δt := almostFlatCoreTarget ε N
  have hCsel : 0 ≤ Csel := almost_flat_core_select_constant_nonneg N hΛ K₀ Cs
  have hM : 0 < M := by linarith [almost_flat_core_log_scale_ge_two ω₀ ε N Λ K₀ Cs]
  have hKosc : 0 < Kosc := by linarith [almost_flat_core_osc_factor_gt_24 hω N]
  have hδt : 0 < δt := almost_flat_core_target_pos hε N
  have hth : 0 < smallMassThreshold := smallMassThreshold_pos
  have hMge : 64 * Csel * Kosc ^ 2 / (smallMassThreshold * δt ^ 2) ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hsq : (8 * Real.sqrt (Csel / (M * smallMassThreshold)) * Kosc) ^ 2 ≤ δt ^ 2 := by
    have hnonneg : 0 ≤ Csel / (M * smallMassThreshold) := by positivity
    have hlhs : (8 * Real.sqrt (Csel / (M * smallMassThreshold)) * Kosc) ^ 2 =
        64 * Csel * Kosc ^ 2 / (M * smallMassThreshold) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hnonneg]
      ring
    rw [hlhs, div_le_iff₀ (mul_pos hM hth)]
    have h1 := (div_le_iff₀ (mul_pos hth (pow_pos hδt 2))).mp hMge
    nlinarith
  exact (sq_le_sq₀ (by positivity) hδt.le).mp hsq

/-- **Steps T1–T5 assembled**: on a Fermi strip satisfying the hypotheses of
`AlmostFlatSectorStatement` for `m₁ = almostFlatCoreMultiplicity` and
`Ω₁ = almostFlatCoreOmega`, there is a sub-arc `0 < c < s₀ < s₁ < d < L` with
base arc-length margins `≥ r₁`, prescribed level turning `2π(N + 2)` at
`t₀ = Ω₁ r₁ / 16`, level length `≤ 4π(N + 2) t₀` at `t₀`, and box total curvature
at most `C_sel / M` on `[Ω₁ r₁ / 32, (32/3) ω₀ Ω₁ r₁] × [c, d]`. -/
theorem almost_flat_core_subsector_select {ω₀ ε : ℝ} (hω : 8 < ω₀) (N : ℕ)
    {c Λ K₀ Cs : ℝ} (hc : 1 / 2 ≤ c) (hΛ : 0 < Λ)
    {J : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ J) (positiveJ : ∀ z, 0 < J z)
    {r₁ L : ℝ} (hr : 0 < r₁) (hL : 0 < L)
    (lengthEq : almostFlatLevelLength J 0 L 0 =
      Λ * (almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs : ℝ) * r₁)
    (kg : ∀ s ∈ Icc 0 L,
      J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s)))
    (turning : almostFlatLevelCurvature J 0 L 0 ≤
      K₀ * (almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs : ℝ))
    (potential : ∀ z ∈ almostFlatStrip L (almostFlatCoreOmega ω₀ ε N Λ K₀ Cs ^ 2 * ω₀ * r₁),
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ Cs / r₁ ^ 2)
    (stable : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ almostFlatStrip L (almostFlatCoreOmega ω₀ ε N Λ K₀ Cs ^ 2 * ω₀ * r₁) →
      0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
        (fun z => c * almostFlatPotential J z) f) :
    let Ω₁ := almostFlatCoreOmega ω₀ ε N Λ K₀ Cs
    let M := almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs
    ∃ a₀ s₀ s₁ b₀ : ℝ, 0 < a₀ ∧ a₀ < s₀ ∧ s₀ < s₁ ∧ s₁ < b₀ ∧ b₀ < L ∧
      r₁ ≤ almostFlatLevelLength J a₀ s₀ 0 ∧
      r₁ ≤ almostFlatLevelLength J s₁ b₀ 0 ∧
      almostFlatLevelCurvature J s₀ s₁ (Ω₁ * r₁ / 16) = 2 * Real.pi * ((N : ℝ) + 2) ∧
      almostFlatLevelLength J s₀ s₁ (Ω₁ * r₁ / 16) ≤
        4 * Real.pi * ((N : ℝ) + 2) * (Ω₁ * r₁ / 16) ∧
      almostFlatTotalCurvature J (Ω₁ * r₁ / 32) (32 / 3 * ω₀ * Ω₁ * r₁) a₀ b₀ ≤
        almostFlatCoreSelectConstant N Λ K₀ Cs / M := by
  intro Ω₁ M
  set R := Ω₁ ^ 2 * ω₀ * r₁ with hR
  set n := almostFlatCoreArcCount ω₀ ε N Λ K₀ Cs with hn
  set Karc := almostFlatCoreArcFactor N Λ with hKarc
  set m₁ := almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs with hm₁
  have hΩ₁ : 128 ≤ Ω₁ := almost_flat_core_omega_ge ω₀ ε N Λ K₀ Cs
  have hM2 : 2 ≤ M := almost_flat_core_log_scale_ge_two ω₀ ε N Λ K₀ Cs
  have hMpos : 0 < M := by linarith
  have hΩpos : 0 < Ω₁ := by linarith
  have hωpos : 0 < ω₀ := by linarith
  have hRpos : 0 < R := by rw [hR]; positivity
  have hnPos : 0 < n := almost_flat_core_arc_count_pos ω₀ ε N Λ K₀ Cs
  have hnReal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
  have hpi := Real.pi_pos
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  -- Step T1: apply Lemma II.1.1 with `Ω = Ω₁ / 32`
  set m : ℝ := (Λ / (3 * Real.pi)) * (m₁ : ℝ) with hm
  set Ktilde : ℝ := max K₀ 0 * (3 * Real.pi / Λ) with hKtilde
  set Cs' : ℝ := max Cs 0 with hCs'
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hKtilde0 : 0 ≤ Ktilde := by rw [hKtilde]; positivity
  have hCs'0 : 0 ≤ Cs' := le_max_right Cs 0
  have hpot' : ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ Cs' / r₁ ^ 2 := by
    intro z hz
    obtain ⟨h0, h1⟩ := potential z hz
    exact ⟨h0, h1.trans (div_le_div_of_nonneg_right (le_max_left Cs 0) (sq_nonneg r₁))⟩
  have hconvex : ∀ s ∈ Icc 0 L, 0 ≤ radialPartial J (polarParameterCLM (0, s)) := by
    intro s hs
    have hkg := kg s hs
    have hJ := positiveJ (polarParameterCLM (0, s))
    nlinarith only [hkg, hJ, hr]
  have hlen : almostFlatLevelLength J 0 L 0 ≤ 3 * Real.pi * m * r₁ := by
    rw [lengthEq, hm]
    have e : 3 * Real.pi * (Λ / (3 * Real.pi) * (m₁ : ℝ)) * r₁ = Λ * (m₁ : ℝ) * r₁ := by
      field_simp
    linarith
  have hturn : almostFlatLevelCurvature J 0 L 0 ≤ Ktilde * m := by
    have e : Ktilde * m = max K₀ 0 * (m₁ : ℝ) := by
      rw [hKtilde, hm]
      field_simp
    rw [e]
    exact turning.trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 0) (Nat.cast_nonneg m₁))
  have hΩ4 : 4 ≤ Ω₁ / 32 := by linarith
  have htopEq : R / (3 * (Ω₁ / 32)) = 32 / 3 * ω₀ * Ω₁ * r₁ := by
    rw [hR]
    field_simp
  have hbotEq : (Ω₁ / 32) * r₁ = Ω₁ * r₁ / 32 := by ring
  have hplateau : (Ω₁ / 32) * r₁ ≤ R / (3 * (Ω₁ / 32)) := by
    rw [htopEq, hbotEq]
    have hΩr : 0 < Ω₁ * r₁ := mul_pos hΩpos hr
    nlinarith only [hω, hΩr]
  have hTCfull := almost_flat_strip_log_total_curvature smoothJ positiveJ hL hr hm0 hc hCs'0
    hKtilde0 hpot' hconvex hlen hturn stable hΩ4 hplateau
  rw [hbotEq, htopEq, almost_flat_core_omega_log ω₀ ε N Λ K₀ Cs] at hTCfull
  -- Step T2: subdivide the base curve into `5 * n` sub-arcs of length `Δu = 4π(N+2) r₁`
  set Δu : ℝ := 4 * Real.pi * ((N : ℝ) + 2) * r₁ with hΔu
  have hΔpos : 0 < Δu := by rw [hΔu]; positivity
  have hrΔ : r₁ ≤ Δu := by
    rw [hΔu]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have h1 : (1 : ℝ) ≤ 4 * Real.pi * ((N : ℝ) + 2) := by
      nlinarith only [hpi3, hNnonneg]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hr.le
  have henough : ((5 * n : ℕ) : ℝ) * Δu ≤ almostFlatLevelLength J 0 L 0 := by
    rw [lengthEq]
    have hfactor := almost_flat_core_arc_factor_bound N hΛ
    have hm1cast : (m₁ : ℝ) = (Karc : ℝ) * (n : ℝ) := by
      rw [hm₁, almostFlatCoreMultiplicity]
      push_cast
      rfl
    rw [hm1cast, hΔu]
    push_cast
    have hprod : 20 * Real.pi * ((N : ℝ) + 2) * ((n : ℝ) * r₁) ≤
        Λ * (Karc : ℝ) * ((n : ℝ) * r₁) :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    linarith
  obtain ⟨σ, hσmono, hσ0, hσrange, hσval⟩ :=
    almost_flat_arclength_points smoothJ positiveJ hL.le hΔpos.le henough
  obtain ⟨arcStrict, _⟩ := almost_flat_base_arclength_strictMono smoothJ positiveJ
  have hσStrict : ∀ j k : ℕ, j < k → k ≤ 5 * n → σ j < σ k := by
    intro j k hjk hk
    apply arcStrict.lt_iff_lt.mp
    change almostFlatLevelLength J 0 (σ j) 0 < almostFlatLevelLength J 0 (σ k) 0
    rw [hσval j (hjk.le.trans hk), hσval k hk]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hjk) hΔpos
  have hboxSub : almostFlatBox (Ω₁ * r₁ / 32) (32 / 3 * ω₀ * Ω₁ * r₁) 0 L ⊆
      almostFlatStrip L R := by
    apply almostFlatBox_subset_strip (by positivity) _ le_rfl le_rfl
    rw [hR]
    have hscale : 0 < ω₀ * Ω₁ * r₁ := by positivity
    have hle : (32 / 3 : ℝ) ≤ Ω₁ := by linarith only [hΩ₁]
    calc 32 / 3 * ω₀ * Ω₁ * r₁ = (32 / 3 : ℝ) * (ω₀ * Ω₁ * r₁) := by ring
      _ ≤ Ω₁ * (ω₀ * Ω₁ * r₁) := mul_le_mul_of_nonneg_right hle hscale.le
      _ = Ω₁ ^ 2 * ω₀ * r₁ := by ring
  have hnonnegBox : ∀ z ∈ almostFlatBox (Ω₁ * r₁ / 32) (32 / 3 * ω₀ * Ω₁ * r₁) 0 L,
      0 ≤ almostFlatPotential J z := fun z hz => (potential z (hboxSub hz)).1
  have habBox : Ω₁ * r₁ / 32 ≤ 32 / 3 * ω₀ * Ω₁ * r₁ := by
    rw [← hbotEq, ← htopEq]
    exact hplateau
  -- Pigeonhole over the `n` blocks `[σ (5*i), σ (5*(i+1))]`
  let τ : ℕ → ℝ := fun k => σ (5 * k)
  have hτ0 : τ 0 = 0 := by simpa [τ] using hσ0
  have hτrange : ∀ k, τ k ∈ Icc 0 L := fun k => hσrange (5 * k)
  obtain ⟨i, hi, hTCblock⟩ := almost_flat_pigeonhole smoothJ positiveJ habBox hτ0 hτrange hnPos
    hnonnegBox
  -- The 5 points inside block `i`
  have hi5 : 5 * i + 5 ≤ 5 * n := by omega
  set p₀ := σ (5 * i)
  set a₀ := σ (5 * i + 1)
  set s₀ := σ (5 * i + 2)
  set p₃ := σ (5 * i + 3)
  set b₀ := σ (5 * i + 4)
  set p₅ := σ (5 * i + 5)
  have h0_a₀ : 0 < a₀ := by
    rw [← hσ0]
    exact hσStrict 0 (5 * i + 1) (by omega) (by omega)
  have hp₀_a₀ : p₀ < a₀ := hσStrict (5 * i) (5 * i + 1) (by omega) (by omega)
  have ha₀_s₀ : a₀ < s₀ := hσStrict (5 * i + 1) (5 * i + 2) (by omega) (by omega)
  have hs₀_p₃ : s₀ < p₃ := hσStrict (5 * i + 2) (5 * i + 3) (by omega) (by omega)
  have hp₃_b₀ : p₃ < b₀ := hσStrict (5 * i + 3) (5 * i + 4) (by omega) (by omega)
  have hb₀_p₅ : b₀ < p₅ := hσStrict (5 * i + 4) (5 * i + 5) (by omega) hi5
  have hb₀_L : b₀ < L := hb₀_p₅.trans_le (hσrange (5 * i + 5)).2
  have hp₀_0 : 0 ≤ p₀ := (hσrange (5 * i)).1
  have hp₅_L : p₅ ≤ L := (hσrange (5 * i + 5)).2
  -- Base arc-length differences on the sub-intervals
  have hslice := almost_flat_slice_continuous smoothJ.continuous 0
  have hdiff : ∀ x y : ℝ, almostFlatLevelLength J x y 0 =
      almostFlatLevelLength J 0 y 0 - almostFlatLevelLength J 0 x 0 := by
    intro x y
    unfold almostFlatLevelLength
    exact (intervalIntegral.integral_interval_sub_left (hslice.intervalIntegrable 0 y)
      (hslice.intervalIntegrable 0 x)).symm
  have hlen_left : almostFlatLevelLength J a₀ s₀ 0 = Δu := by
    rw [hdiff, hσval (5 * i + 2) (by omega), hσval (5 * i + 1) (by omega)]
    push_cast
    ring
  have hlen_mid : almostFlatLevelLength J s₀ p₃ 0 = Δu := by
    rw [hdiff, hσval (5 * i + 3) (by omega), hσval (5 * i + 2) (by omega)]
    push_cast
    ring
  have hlen_right : almostFlatLevelLength J p₃ b₀ 0 = Δu := by
    rw [hdiff, hσval (5 * i + 4) (by omega), hσval (5 * i + 3) (by omega)]
    push_cast
    ring
  -- Step T4: select `s₁ ∈ Icc s₀ p₃` with level curvature `2π(N+2)` at `t₀ = Ω₁ r₁ / 16`
  have hturn_mid : 2 * Real.pi * ((N : ℝ) + 2) ≤ almostFlatLevelCurvature J s₀ p₃ 0 := by
    have hfrom := almost_flat_turning_from_length smoothJ hs₀_p₃.le hr (fun s hs =>
      kg s ⟨(h0_a₀.trans ha₀_s₀).le.trans hs.1, hs.2.trans (hp₃_b₀.trans hb₀_L).le⟩)
    rw [hlen_mid, hΔu] at hfrom
    have e : 4 * Real.pi * ((N : ℝ) + 2) * r₁ / (2 * r₁) = 2 * Real.pi * ((N : ℝ) + 2) := by
      field_simp
      ring
    linarith only [hfrom, e]
  have ht₀mem : Ω₁ * r₁ / 16 ∈ Icc 0 R := by
    refine ⟨by positivity, ?_⟩
    rw [hR]
    have hΩr : 0 < Ω₁ * r₁ := mul_pos hΩpos hr
    have h1 : (1 / 16 : ℝ) ≤ Ω₁ * ω₀ := by nlinarith only [hΩ₁, hω]
    calc Ω₁ * r₁ / 16 = (1 / 16 : ℝ) * (Ω₁ * r₁) := by ring
      _ ≤ (Ω₁ * ω₀) * (Ω₁ * r₁) := mul_le_mul_of_nonneg_right h1 hΩr.le
      _ = Ω₁ ^ 2 * ω₀ * r₁ := by ring
  have hnonnegStrip : ∀ z ∈ almostFlatBox 0 R 0 L, 0 ≤ almostFlatPotential J z :=
    fun z hz => (potential z hz).1
  obtain ⟨s₁, hs₁mem, hcurv_eq⟩ := almost_flat_turning_select smoothJ positiveJ
    (h0_a₀.trans ha₀_s₀).le hs₀_p₃.le (hp₃_b₀.trans hb₀_L).le ht₀mem
    (by positivity) hnonnegStrip hturn_mid
  have hs₀_s₁ : s₀ < s₁ := by
    rcases hs₁mem.1.eq_or_lt with heq | hlt
    · exfalso
      rw [← heq] at hcurv_eq
      simp [almostFlatLevelCurvature] at hcurv_eq
      have : (0 : ℝ) < 2 * Real.pi * ((N : ℝ) + 2) := by positivity
      linarith
    · exact hlt
  have hs₁_b₀ : s₁ < b₀ := hs₁mem.2.trans_lt hp₃_b₀
  -- Right margin `r₁ ≤ almostFlatLevelLength J s₁ b₀ 0`
  have hrightMargin : r₁ ≤ almostFlatLevelLength J s₁ b₀ 0 := by
    have hsplit : almostFlatLevelLength J s₁ b₀ 0 =
        almostFlatLevelLength J s₁ p₃ 0 + almostFlatLevelLength J p₃ b₀ 0 := by
      unfold almostFlatLevelLength
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hslice.intervalIntegrable s₁ p₃) (hslice.intervalIntegrable p₃ b₀)).symm
    have hnn := almost_flat_level_length_nonneg positiveJ hs₁mem.2 0
    rw [hsplit, hlen_right]
    linarith
  -- Step T5: level length bound at `t₀ = Ω₁ r₁ / 16`
  have hlen_t₀ : almostFlatLevelLength J s₀ s₁ (Ω₁ * r₁ / 16) ≤
      4 * Real.pi * ((N : ℝ) + 2) * (Ω₁ * r₁ / 16) := by
    have hsub := almost_flat_subarc_length smoothJ positiveJ (h0_a₀.trans ha₀_s₀).le hs₀_s₁.le
      (hs₁_b₀.trans hb₀_L).le ht₀mem hr hnonnegStrip (fun σ hσ =>
        kg σ ⟨(h0_a₀.trans ha₀_s₀).le.trans hσ.1, hσ.2.trans (hs₁_b₀.trans hb₀_L).le⟩)
    rw [hcurv_eq] at hsub
    have h2r : 2 * r₁ ≤ Ω₁ * r₁ / 16 := by nlinarith only [hΩ₁, hr]
    have hfac : 0 ≤ 2 * Real.pi * ((N : ℝ) + 2) := by positivity
    nlinarith only [hsub, h2r, hfac]
  -- Box total curvature bound: `[a₀, b₀] ⊆ [p₀, p₅]` and `TC(p₀, p₅) ≤ TC(0, L) / n ≤ C_sel / M`
  have hTCsub : almostFlatTotalCurvature J (Ω₁ * r₁ / 32) (32 / 3 * ω₀ * Ω₁ * r₁) a₀ b₀ ≤
      almostFlatTotalCurvature J (Ω₁ * r₁ / 32) (32 / 3 * ω₀ * Ω₁ * r₁) p₀ p₅ := by
    have s1 := almost_flat_total_curvature_split smoothJ positiveJ
      (Ω₁ * r₁ / 32) (32 / 3 * ω₀ * Ω₁ * r₁) p₀ a₀ p₅
    have s2 := almost_flat_total_curvature_split smoothJ positiveJ
      (Ω₁ * r₁ / 32) (32 / 3 * ω₀ * Ω₁ * r₁) a₀ b₀ p₅
    have hnn1 := almost_flat_total_curvature_nonneg smoothJ positiveJ habBox hp₀_a₀.le
      (fun z hz => hnonnegBox z ⟨hz.1, hz.2.1, hp₀_0.trans_lt hz.2.2.1,
        hz.2.2.2.trans_le (ha₀_s₀.trans (hs₀_p₃.trans (hp₃_b₀.trans hb₀_L))).le⟩)
    have hnn2 := almost_flat_total_curvature_nonneg smoothJ positiveJ habBox hb₀_p₅.le
      (fun z hz => hnonnegBox z ⟨hz.1, hz.2.1,
        (h0_a₀.trans (ha₀_s₀.trans (hs₀_p₃.trans hp₃_b₀))).trans hz.2.2.1,
        hz.2.2.2.trans_le hp₅_L⟩)
    linarith
  have hτnext : τ (i + 1) = p₅ := congrArg σ (by ring)
  rw [hτnext] at hTCblock
  have hTCdiv : almostFlatTotalCurvature J (Ω₁ * r₁ / 32) (32 / 3 * ω₀ * Ω₁ * r₁) a₀ b₀ ≤
      almostFlatCoreSelectConstant N Λ K₀ Cs / M := by
    have hstep1 := hTCsub.trans hTCblock
    have hstep2 : almostFlatTotalCurvature J (Ω₁ * r₁ / 32) (32 / 3 * ω₀ * Ω₁ * r₁) 0 L / (n : ℝ) ≤
        (almostFlatSideConstant Cs' * (R / r₁) +
          almostFlatLogConstant Cs' Ktilde * (m + R / r₁) / M) / (n : ℝ) :=
      div_le_div_of_nonneg_right hTCfull hnReal.le
    set C₁ := almostFlatSideConstant Cs'
    set C₂ := almostFlatLogConstant Cs' Ktilde
    set X := Ω₁ ^ 2 * ω₀
    have hC₁0 : 0 ≤ C₁ := by
      unfold C₁ almostFlatSideConstant
      have := almostFlatShift_ge_one Cs'
      have := almostFlatProfileBound_pos
      positivity
    have hC₂0 : 0 ≤ C₂ := by
      unfold C₂ almostFlatLogConstant
      have := almostFlatAreaConstant_nonneg (Cs := Cs') hKtilde0
      have := almostFlatProfileBound_pos
      positivity
    have hRr : R / r₁ = X := by rw [hR]; field_simp
    have hXn : X / (n : ℝ) ≤ 1 / M := by
      have hnge := almost_flat_core_arc_count_ge ω₀ ε N Λ K₀ Cs
      rw [div_le_div_iff₀ hnReal hMpos, one_mul]
      exact hnge
    have hXnM : X / (n : ℝ) / M ≤ 1 / M := by
      have h1 : X / (n : ℝ) / M ≤ 1 / M / M := div_le_div_of_nonneg_right hXn hMpos.le
      have h2 : 1 / M / M ≤ 1 / M := by
        rw [div_div, one_div_le_one_div (mul_pos hMpos hMpos) hMpos]
        nlinarith only [hM2]
      exact h1.trans h2
    have hmdiv : m / (n : ℝ) = (Λ / (3 * Real.pi)) * (Karc : ℝ) := by
      rw [hm, hm₁, almostFlatCoreMultiplicity]
      push_cast
      rw [← hKarc, ← hn]
      field_simp [hnReal.ne']
    have hsplit : (C₁ * (R / r₁) + C₂ * (m + R / r₁) / M) / (n : ℝ) =
        C₁ * (X / (n : ℝ)) + C₂ * (m / (n : ℝ)) / M + C₂ * (X / (n : ℝ) / M) := by
      rw [hRr]
      field_simp [hnReal.ne', hMpos.ne']
      ring
    have hfinal : C₁ * (X / (n : ℝ)) + C₂ * (m / (n : ℝ)) / M + C₂ * (X / (n : ℝ) / M) ≤
        almostFlatCoreSelectConstant N Λ K₀ Cs / M := by
      have h1 : C₁ * (X / (n : ℝ)) ≤ C₁ * (1 / M) := mul_le_mul_of_nonneg_left hXn hC₁0
      have h2 : C₂ * (X / (n : ℝ) / M) ≤ C₂ * (1 / M) := mul_le_mul_of_nonneg_left hXnM hC₂0
      have hrhs : almostFlatCoreSelectConstant N Λ K₀ Cs / M =
          C₁ * (1 / M) + C₂ * ((Λ / (3 * Real.pi)) * (Karc : ℝ)) / M + C₂ * (1 / M) := by
        have hdef : almostFlatCoreSelectConstant N Λ K₀ Cs =
            C₁ + C₂ * ((Λ / (3 * Real.pi)) * (Karc : ℝ) + 1) := rfl
        rw [hdef]
        ring
      rw [hmdiv, hrhs]
      linarith only [h1, h2]
    exact (hstep1.trans hstep2).trans (hsplit ▸ hfinal)
  exact ⟨a₀, s₀, s₁, b₀, h0_a₀, ha₀_s₀, hs₀_s₁, hs₁_b₀, hb₀_L, hlen_left.symm ▸ hrΔ,
    hrightMargin, hcurv_eq, hlen_t₀, hTCdiv⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_core_arc_factor_bound
#print axioms TwoAxisHelicoid.almost_flat_core_omega_ge
#print axioms TwoAxisHelicoid.almost_flat_core_mass_small
#print axioms TwoAxisHelicoid.almost_flat_core_oscillation_le
#print axioms TwoAxisHelicoid.almost_flat_core_subsector_select
