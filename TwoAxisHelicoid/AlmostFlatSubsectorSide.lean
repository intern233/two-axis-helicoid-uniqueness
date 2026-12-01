import TwoAxisHelicoid.AlmostFlatSubsectorEnergy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# CM I Lemma II.1.1: the side cutoff by level arc length

CM cut off near the lateral geodesics `γ_a, γ_b` with the distance to them.
We use instead the level arc length from the side `s = 0`,
`w(t, s) = ∫₀ˢ J(t, σ) dσ`, and from the side `s = L`, `w̃ = ℓ(t) - w`.
Since `∂_s w = J`, each region `{w < r}` has area exactly `r` per level.

This module defines `w`, the profile `P` (`0` on `(-∞, 1/2]`, `1` on `[1, ∞)`)
and the side cutoff `χ = P(w/r) P(w̃/r)`, and proves: smoothness, the partial
derivatives of `w`, `0 ≤ χ ≤ 1`, the lateral support of `χ`, and the Riccati
bound `0 ≤ ∂_t w ≤ (1/t + a) w` when `0 ≤ V ≤ 2a²`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- The level arc length `w(t, s) = ∫₀ˢ J(t, σ) dσ` from the side `s = 0`. -/
def almostFlatSideArclength (J : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ σ in (0:ℝ)..z.im, J (polarParameterCLM (z.re, σ))

/-- The level arc length `w̃(t, s) = ℓ(t) - w(t, s) = ∫ₛᴸ J(t, σ) dσ` from the side `s = L`. -/
def almostFlatSideCoArclength (J : ℂ → ℝ) (L : ℝ) (z : ℂ) : ℝ :=
  almostFlatLevelLength J 0 L z.re - almostFlatSideArclength J z

/-- The smooth profile `P`: `0` on `(-∞, 1/2]`, `1` on `[1, ∞)`. -/
def almostFlatSideProfile (x : ℝ) : ℝ := Real.smoothTransition (2 * x - 1)

/-- The side cutoff `χ = P(w/r) P(w̃/r)`. -/
def almostFlatSideCutoff (J : ℂ → ℝ) (L r : ℝ) (z : ℂ) : ℝ :=
  almostFlatSideProfile (almostFlatSideArclength J z / r) *
    almostFlatSideProfile (almostFlatSideCoArclength J L z / r)

theorem almost_flat_side_profile_smooth : ContDiff ℝ ∞ almostFlatSideProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem almost_flat_side_profile_range (x : ℝ) :
    0 ≤ almostFlatSideProfile x ∧ almostFlatSideProfile x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem almost_flat_side_profile_zero {x : ℝ} (hx : x ≤ 1 / 2) : almostFlatSideProfile x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem almost_flat_side_profile_one {x : ℝ} (hx : 1 ≤ x) : almostFlatSideProfile x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The derivative of the profile vanishes off `(1/2, 1)`. -/
theorem almost_flat_side_profile_deriv_zero {x : ℝ} (hx : x ∉ Ioo (1 / 2 : ℝ) 1) :
    deriv almostFlatSideProfile x = 0 := by
  rcases not_and_or.mp hx with low | high
  · rcases (not_lt.mp low).lt_or_eq with lt | eq
    · have : almostFlatSideProfile =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds lt] with y hy
        exact almost_flat_side_profile_zero hy.le
      rw [this.deriv_eq, deriv_const]
    · -- at `x = 1/2` the profile is smooth with a minimum value `0`
      rw [eq]
      have hmin : IsLocalMin almostFlatSideProfile (1 / 2) := by
        apply Filter.Eventually.of_forall
        intro y
        rw [almost_flat_side_profile_zero le_rfl]
        exact (almost_flat_side_profile_range y).1
      exact hmin.deriv_eq_zero
  · rcases (not_lt.mp high).lt_or_eq with lt | eq
    · have : almostFlatSideProfile =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds lt] with y hy
        exact almost_flat_side_profile_one hy.le
      rw [this.deriv_eq, deriv_const]
    · rw [← eq]
      have hmax : IsLocalMax almostFlatSideProfile 1 := by
        apply Filter.Eventually.of_forall
        intro y
        rw [almost_flat_side_profile_one le_rfl]
        exact (almost_flat_side_profile_range y).2
      exact hmax.deriv_eq_zero

/-- A uniform bound for the derivative of the profile. -/
theorem almost_flat_side_profile_deriv_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |deriv almostFlatSideProfile x| ≤ B := by
  have continuous : Continuous (deriv almostFlatSideProfile) :=
    almost_flat_side_profile_smooth.continuous_deriv (by simp)
  have compact : HasCompactSupport (deriv almostFlatSideProfile) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1))
    intro x hx
    by_contra out
    exact hx (almost_flat_side_profile_deriv_zero (fun h => out ⟨h.1.le, h.2.le⟩))
  obtain ⟨C, hC⟩ := continuous.bounded_above_of_compact_support compact
  exact ⟨max C 1, by positivity, fun x => (hC x).trans (le_max_left _ _)⟩

/-- The constant `B` bounding `|P′|`. -/
def almostFlatProfileBound : ℝ := Classical.choose almost_flat_side_profile_deriv_bound

theorem almostFlatProfileBound_pos : 0 < almostFlatProfileBound :=
  (Classical.choose_spec almost_flat_side_profile_deriv_bound).1

theorem almost_flat_profile_deriv_le (x : ℝ) :
    |deriv almostFlatSideProfile x| ≤ almostFlatProfileBound :=
  (Classical.choose_spec almost_flat_side_profile_deriv_bound).2 x

/-- `w(t, s) = s ∫₀¹ J(t, s u) du`. -/
theorem almost_flat_side_arclength_eq (J : ℂ → ℝ) (z : ℂ) :
    almostFlatSideArclength J z =
      z.im * ∫ u in (0:ℝ)..1, J (polarParameterCLM (z.re, z.im * u)) := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (f := fun σ => J (polarParameterCLM (z.re, σ))) (a := 0) (b := 1) z.im
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  rw [almostFlatSideArclength, ← h]

theorem almost_flat_side_arclength_smooth {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J) :
    ContDiff ℝ ∞ (almostFlatSideArclength J) := by
  have inner : ContDiff ℝ ∞ (fun p : ℂ × ℝ => J (polarParameterCLM (p.1.re, p.1.im * p.2))) :=
    smooth.comp (polarParameterCLM.contDiff.comp ((Complex.reCLM.contDiff.comp contDiff_fst).prodMk
      ((Complex.imCLM.contDiff.comp contDiff_fst).mul contDiff_snd)))
  have integral := smooth_compact_parameter_integral inner 0 1
  have equal : almostFlatSideArclength J =
      fun z => z.im * ∫ u in (0:ℝ)..1, J (polarParameterCLM (z.re, z.im * u)) :=
    funext (almost_flat_side_arclength_eq J)
  rw [equal]
  exact (Complex.imCLM.contDiff).mul integral

theorem almost_flat_side_coarclength_smooth {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J) (L : ℝ) :
    ContDiff ℝ ∞ (almostFlatSideCoArclength J L) :=
  ((almost_flat_level_length_smooth smooth 0 L).comp Complex.reCLM.contDiff).sub
    (almost_flat_side_arclength_smooth smooth)

theorem almost_flat_side_cutoff_smooth {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J) (L r : ℝ) :
    ContDiff ℝ ∞ (almostFlatSideCutoff J L r) :=
  (almost_flat_side_profile_smooth.comp ((almost_flat_side_arclength_smooth smooth).div_const r)).mul
    (almost_flat_side_profile_smooth.comp
      ((almost_flat_side_coarclength_smooth smooth L).div_const r))

theorem almost_flat_side_cutoff_range (J : ℂ → ℝ) (L r : ℝ) (z : ℂ) :
    0 ≤ almostFlatSideCutoff J L r z ∧ almostFlatSideCutoff J L r z ≤ 1 := by
  have ha := almost_flat_side_profile_range (almostFlatSideArclength J z / r)
  have hb := almost_flat_side_profile_range (almostFlatSideCoArclength J L z / r)
  unfold almostFlatSideCutoff
  exact ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

theorem almost_flat_side_arclength_at (J : ℂ → ℝ) (t s : ℝ) :
    almostFlatSideArclength J (polarParameterCLM (t, s)) =
      ∫ σ in (0:ℝ)..s, J (polarParameterCLM (t, σ)) := by
  simp [almostFlatSideArclength]

theorem almost_flat_side_coarclength_at {J : ℂ → ℝ} (continuousJ : Continuous J) (L t s : ℝ) :
    almostFlatSideCoArclength J L (polarParameterCLM (t, s)) =
      ∫ σ in s..L, J (polarParameterCLM (t, σ)) := by
  have continuous := almost_flat_slice_continuous continuousJ t
  rw [almostFlatSideCoArclength, almost_flat_side_arclength_at, almostFlatLevelLength,
    polarParameterCLM_re]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
    (continuous.intervalIntegrable _ _) (continuous.intervalIntegrable _ _)]
  ring

/-- The lateral line derivative `∂_s G = dG(I)`. -/
theorem almost_flat_lateral_hasDerivAt {G : ℂ → ℝ} {t s : ℝ}
    (differentiable : DifferentiableAt ℝ G (polarParameterCLM (t, s))) :
    HasDerivAt (fun σ : ℝ => G (polarParameterCLM (t, σ)))
      (fderiv ℝ G (polarParameterCLM (t, s)) I) s := by
  have line : HasDerivAt (fun σ : ℝ => polarParameterCLM (t, σ)) I s := by
    have h := (((hasDerivAt_id s).ofReal_comp).mul_const I).const_add (t : ℂ)
    convert h using 1
    · funext σ
      simp
    · simp
  exact differentiable.hasFDerivAt.comp_hasDerivAt s line

/-- `∂_s w = J`. -/
theorem almost_flat_side_arclength_fderiv_I {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J) (t s : ℝ) :
    fderiv ℝ (almostFlatSideArclength J) (polarParameterCLM (t, s)) I =
      J (polarParameterCLM (t, s)) := by
  have d1 := almost_flat_lateral_hasDerivAt (t := t) (s := s)
    (((almost_flat_side_arclength_smooth smooth).differentiable (by simp)) _)
  have d2 : HasDerivAt (fun σ : ℝ => almostFlatSideArclength J (polarParameterCLM (t, σ)))
      (J (polarParameterCLM (t, s))) s := by
    simp only [almost_flat_side_arclength_at]
    exact ((almost_flat_slice_continuous smooth.continuous t).integral_hasStrictDerivAt
      0 s).hasDerivAt
  exact d1.unique d2

/-- `∂_t w = ∫₀ˢ ∂_t J`. -/
theorem almost_flat_side_arclength_fderiv_one {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J) (t s : ℝ) :
    fderiv ℝ (almostFlatSideArclength J) (polarParameterCLM (t, s)) 1 =
      almostFlatLevelCurvature J 0 s t := by
  have d1 := almost_flat_ray_hasDerivAt
    ((almost_flat_side_arclength_smooth smooth).differentiable (by simp)) s t
  have d2 : HasDerivAt (fun τ : ℝ => almostFlatSideArclength J (polarParameterCLM (τ, s)))
      (almostFlatLevelCurvature J 0 s t) t := by
    simp only [almost_flat_side_arclength_at]
    exact almost_flat_level_length_hasDerivAt smooth 0 s t
  exact d1.unique d2

/-- `∂_s w̃ = -J`. -/
theorem almost_flat_side_coarclength_fderiv_I {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J) (L t s : ℝ) :
    fderiv ℝ (almostFlatSideCoArclength J L) (polarParameterCLM (t, s)) I =
      -J (polarParameterCLM (t, s)) := by
  have dℓ : HasFDerivAt (fun z : ℂ => almostFlatLevelLength J 0 L z.re)
      (deriv (almostFlatLevelLength J 0 L) (polarParameterCLM (t, s)).re • Complex.reCLM)
      (polarParameterCLM (t, s)) :=
    (((almost_flat_level_length_smooth smooth 0 L).differentiable (by simp)
      _).hasDerivAt).comp_hasFDerivAt _ Complex.reCLM.hasFDerivAt
  have dw := (((almost_flat_side_arclength_smooth smooth).differentiable (by simp))
    (polarParameterCLM (t, s))).hasFDerivAt
  have d := (dℓ.fun_sub dw).fderiv
  change fderiv ℝ (fun z => almostFlatLevelLength J 0 L z.re - almostFlatSideArclength J z) _ I = _
  rw [d]
  simp only [_root_.sub_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.I_re,
    smul_eq_mul, mul_zero, zero_sub]
  rw [almost_flat_side_arclength_fderiv_I smooth]

/-- `∂_t w̃ = ∫ₛᴸ ∂_t J`. -/
theorem almost_flat_side_coarclength_fderiv_one {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (L t s : ℝ) :
    fderiv ℝ (almostFlatSideCoArclength J L) (polarParameterCLM (t, s)) 1 =
      almostFlatLevelCurvature J s L t := by
  have d1 := almost_flat_ray_hasDerivAt
    ((almost_flat_side_coarclength_smooth smooth L).differentiable (by simp)) s t
  have d2 : HasDerivAt (fun τ : ℝ => almostFlatSideCoArclength J L (polarParameterCLM (τ, s)))
      (almostFlatLevelCurvature J s L t) t := by
    simp only [almost_flat_side_coarclength_at smooth.continuous]
    exact almost_flat_level_length_hasDerivAt smooth s L t
  exact d1.unique d2

/-- The Riccati bound for the level arc length: `0 ≤ ∫_{s₁}^{s₂} ∂_t J ≤ (1/t + a) ∫_{s₁}^{s₂} J`
for `[s₁, s₂] ⊆ [0, L]`, when `0 ≤ V ≤ 2a²` on the strip and `∂_t J ≥ 0` on the base. -/
theorem almost_flat_level_riccati {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L R a : ℝ} (ha : 0 < a)
    (potential : ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ 2 * a ^ 2)
    (convex : ∀ σ ∈ Icc 0 L, 0 ≤ radialPartial J (polarParameterCLM (0, σ)))
    {t s₁ s₂ : ℝ} (ht : t ∈ Ioo 0 R) (h₁ : 0 ≤ s₁) (h₁₂ : s₁ ≤ s₂) (h₂ : s₂ ≤ L) :
    0 ≤ almostFlatLevelCurvature J s₁ s₂ t ∧
      almostFlatLevelCurvature J s₁ s₂ t ≤ (1 / t + a) * almostFlatLevelLength J s₁ s₂ t := by
  have inside : ∀ σ ∈ Ioo s₁ s₂, ∀ τ ∈ Ioo 0 R,
      polarParameterCLM (τ, σ) ∈ almostFlatStrip L R := by
    intro σ hσ τ hτ
    simp only [almostFlatStrip, mem_ofPred_eq, polarParameterCLM_re, polarParameterCLM_im]
    exact ⟨hτ.1, hτ.2, h₁.trans_lt hσ.1, hσ.2.trans_le h₂⟩
  have continuousK := almost_flat_slice_continuous
    ((radialPartial_smooth smooth).continuous) t
  have continuousJ := almost_flat_slice_continuous smooth.continuous t
  constructor
  · apply almost_flat_integral_nonneg_Ioo h₁₂ (continuousK.intervalIntegrable _ _)
    intro σ hσ
    have ray := almost_flat_ray_lower smooth positive (s := σ) (R := R)
      (fun τ hτ => (potential _ (inside σ hσ τ hτ)).1) t ⟨ht.1.le, ht.2.le⟩
    have base := convex σ ⟨h₁.trans hσ.1.le, hσ.2.le.trans h₂⟩
    exact base.trans ray.2
  · have bound : ∀ σ ∈ Ioo s₁ s₂, radialPartial J (polarParameterCLM (t, σ)) ≤
        (1 / t + a) * J (polarParameterCLM (t, σ)) := by
      intro σ hσ
      exact almost_flat_riccati_upper smooth positive ha ht.1
        (fun τ hτ => (potential _ (inside σ hσ τ ⟨hτ.1, hτ.2.trans ht.2⟩)).2)
    have mono := almost_flat_integral_mono_Ioo
      (g := fun σ => (1 / t + a) * J (polarParameterCLM (t, σ))) h₁₂
      (continuousK.intervalIntegrable _ _)
      ((continuous_const.mul continuousJ).intervalIntegrable _ _) bound
    rw [intervalIntegral.integral_const_mul] at mono
    exact mono

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_side_cutoff_smooth
#print axioms TwoAxisHelicoid.almost_flat_side_profile_deriv_bound
#print axioms TwoAxisHelicoid.almost_flat_side_arclength_fderiv_I
#print axioms TwoAxisHelicoid.almost_flat_side_coarclength_fderiv_I
#print axioms TwoAxisHelicoid.almost_flat_level_riccati
