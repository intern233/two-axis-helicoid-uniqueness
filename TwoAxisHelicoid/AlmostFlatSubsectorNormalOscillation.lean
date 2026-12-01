import TwoAxisHelicoid.AlmostFlatSubsectorNormalRay
import TwoAxisHelicoid.LocalMinimalCurvatureTransport
import TwoAxisHelicoid.AlmostFlatSubsectorEnergy

/-!
# CM I §II.1, step T7 (A7): the oscillation of the normal (II.1.30)

On a minimal surface `‖dN v‖ = κ ‖dX v‖` (`local_minimal_normal_derivative_length`). For a
Fermi-parametrized strip `‖X_t‖ = 1` and `‖X_s‖ = J`, so the unit normal `N` moves at speed `κ`
along rays and at speed `κ J` along level curves. With the decay `t κ ≤ A` of (II.1.29)
(`almost_flat_parameter_sector_decay`):
* `almost_flat_fermi_normal_ray`: along a ray `[t₁, t₂]`, `N` moves by at most `A log (t₂/t₁)`;
* `almost_flat_fermi_normal_level`: along a level arc at height `t`, `N` moves by at most
  `(A / t) ℓ(t)`;
* `almost_flat_fermi_normal_oscillation` (II.1.30): on a box `[t₀, t₁] × [s₀, s₁]` with
  `ℓ(t₀) ≤ Λ t₀` (II.1.28), `‖N(z) - N(z')‖ ≤ A (Λ + 2 log (t₁ / t₀))`.
CM's form `C (log ω + 1) / √log Ω₁` follows with `A ~ √(TC/ε₀)`, `t₁/t₀ = 48ω`, `Λ = 14π`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix
open scoped ContDiff Topology Interval

/-- The parameter level `σ ↦ t + σ i` has speed `i`. -/
theorem almost_flat_normal_level_param_hasDerivAt (t σ : ℝ) :
    HasDerivAt (fun σ : ℝ => polarParameterCLM (t, σ)) I σ := by
  have h : HasDerivAt (fun σ : ℝ => (t : ℂ) + (σ : ℂ) * I) I σ := by
    simpa using (((hasDerivAt_id σ).ofReal_comp).mul_const I).const_add (t : ℂ)
  convert h using 1
  funext σ
  simp

/-- The differential of a Fermi strip is injective on `W`. -/
theorem almost_flat_normal_injective {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
    (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    Function.Injective (fderiv ℝ X z) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra nonzero
  have positive := polarDiagonalBilinear_positive z (fermi.positiveJ z) v nonzero
  rw [← fermi.metric z hz v v, hv, map_zero, inner_zero_left] at positive
  exact lt_irrefl 0 positive

/-- The unit normal moves at speed `κ` along rays and `κ J` along levels. -/
theorem almost_flat_normal_speed {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
    (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    ‖fderiv ℝ (euclideanUnitChartNormal X) z 1‖ = chartCurvatureScale X z ∧
      ‖fderiv ℝ (euclideanUnitChartNormal X) z I‖ = chartCurvatureScale X z * J z := by
  have regular : ∀ w ∈ W, ContDiffAt ℝ ∞ X w ∧ Function.Injective (fderiv ℝ X w) :=
    fun w hw => ⟨fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hw),
      almost_flat_normal_injective fermi hw⟩
  obtain ⟨dAA, -, dBB⟩ := fermi.dot hz
  have speed1 : ‖coordinateToEuclidean (fderiv ℝ X z 1)‖ = 1 := by
    have h := almost_flat_normal_norm_sq (fderiv ℝ X z 1)
    rw [dAA] at h
    have := norm_nonneg (coordinateToEuclidean (fderiv ℝ X z 1))
    nlinarith
  have speedI : ‖coordinateToEuclidean (fderiv ℝ X z I)‖ = J z := by
    have h := almost_flat_normal_norm_sq (fderiv ℝ X z I)
    rw [dBB] at h
    have := norm_nonneg (coordinateToEuclidean (fderiv ℝ X z I))
    have Jpos := fermi.positiveJ z
    nlinarith
  constructor
  · rw [local_minimal_normal_derivative_length fermi.openW regular hz (fermi.minimal z hz) 1,
      speed1, mul_one]
  · rw [local_minimal_normal_derivative_length fermi.openW regular hz (fermi.minimal z hz) I,
      speedI]

/-- The unit normal is differentiable on `W`. -/
theorem almost_flat_normal_differentiableAt {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    DifferentiableAt ℝ (euclideanUnitChartNormal X) z :=
  (euclideanUnitChartNormal_contDiffAt
    ((fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hz)).of_le (by norm_num))
    (almost_flat_normal_injective fermi hz)).differentiableAt one_ne_zero

/-- **The normal along a ray (A7).** If `τ κ(τ + s i) ≤ A` on `[t₁, t₂]` (`t₁ > 0`), the unit
normal moves by at most `A log (t₂ / t₁)`. -/
theorem almost_flat_fermi_normal_ray {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {s t₁ t₂ A : ℝ} (ht₁ : 0 < t₁)
    (ht : t₁ ≤ t₂) (inW : ∀ τ ∈ Icc t₁ t₂, polarParameterCLM (τ, s) ∈ W)
    (decay : ∀ τ ∈ Icc t₁ t₂, τ * chartCurvatureScale X (polarParameterCLM (τ, s)) ≤ A) :
    ‖euclideanUnitChartNormal X (polarParameterCLM (t₂, s)) -
        euclideanUnitChartNormal X (polarParameterCLM (t₁, s))‖ ≤ A * Real.log (t₂ / t₁) := by
  set c := euclideanUnitChartNormal X (polarParameterCLM (t₁, s)) with hc
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ =>
    euclideanUnitChartNormal X (polarParameterCLM (τ, s)) - c
  let f' : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ =>
    fderiv ℝ (euclideanUnitChartNormal X) (polarParameterCLM (τ, s)) 1
  have derivative : ∀ τ ∈ Icc t₁ t₂, HasDerivAt f (f' τ) τ := by
    intro τ hτ
    have hg := (almost_flat_normal_differentiableAt fermi (inW τ hτ)).hasFDerivAt.comp_hasDerivAt
      τ (almost_flat_ray_param_hasDerivAt s τ)
    exact hg.sub_const c
  have continuousF : ContinuousOn f (Icc t₁ t₂) := fun τ hτ =>
    (derivative τ hτ).continuousAt.continuousWithinAt
  let B : ℝ → ℝ := fun τ => A * (Real.log τ - Real.log t₁)
  have derivB : ∀ τ ∈ Ico t₁ t₂, HasDerivWithinAt B (A * τ⁻¹) (Ici τ) τ := by
    intro τ hτ
    have hlog := Real.hasDerivAt_log (ht₁.trans_le hτ.1).ne'
    exact ((hlog.sub_const (Real.log t₁)).const_mul A).hasDerivWithinAt
  have continuousB : ContinuousOn B (Icc t₁ t₂) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.sub _ continuousOn_const
    exact Real.continuousOn_log.mono fun τ hτ => (ht₁.trans_le hτ.1).ne'
  have start : ‖f t₁‖ ≤ B t₁ := by
    simp only [f, B, hc, sub_self, norm_zero, mul_zero, le_refl]
  have bound : ∀ τ ∈ Ico t₁ t₂, ‖f' τ‖ ≤ A * τ⁻¹ := by
    intro τ hτ
    have hτ' : τ ∈ Icc t₁ t₂ := Ico_subset_Icc_self hτ
    have τpos : 0 < τ := ht₁.trans_le hτ.1
    have d := decay τ hτ'
    calc ‖f' τ‖ = chartCurvatureScale X (polarParameterCLM (τ, s)) :=
          (almost_flat_normal_speed fermi (inW τ hτ')).1
      _ ≤ A * τ⁻¹ := by
        rw [le_mul_inv_iff₀ τpos]
        linarith
  have result := image_norm_le_of_norm_deriv_right_le_deriv_boundary' continuousF
    (fun τ hτ => (derivative τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) start continuousB
    derivB bound (right_mem_Icc.mpr ht)
  simp only [f, B] at result
  rwa [← Real.log_div (ht₁.trans_le ht).ne' ht₁.ne'] at result

/-- **The normal along a level (A7).** If `t κ(t + σ i) ≤ A` on `[s₁, s₂]` (`t > 0`), the unit
normal moves by at most `(A / t) ℓ(t)` along the level arc. -/
theorem almost_flat_fermi_normal_level {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {t s₁ s₂ A : ℝ} (ht : 0 < t)
    (hs : s₁ ≤ s₂) (inW : ∀ σ ∈ Icc s₁ s₂, polarParameterCLM (t, σ) ∈ W)
    (decay : ∀ σ ∈ Icc s₁ s₂, t * chartCurvatureScale X (polarParameterCLM (t, σ)) ≤ A) :
    ‖euclideanUnitChartNormal X (polarParameterCLM (t, s₂)) -
        euclideanUnitChartNormal X (polarParameterCLM (t, s₁))‖ ≤
      A / t * almostFlatLevelLength J s₁ s₂ t := by
  set c := euclideanUnitChartNormal X (polarParameterCLM (t, s₁)) with hc
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ =>
    euclideanUnitChartNormal X (polarParameterCLM (t, σ)) - c
  let f' : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ =>
    fderiv ℝ (euclideanUnitChartNormal X) (polarParameterCLM (t, σ)) I
  have derivative : ∀ σ ∈ Icc s₁ s₂, HasDerivAt f (f' σ) σ := by
    intro σ hσ
    have hg := (almost_flat_normal_differentiableAt fermi (inW σ hσ)).hasFDerivAt.comp_hasDerivAt
      σ (almost_flat_normal_level_param_hasDerivAt t σ)
    exact hg.sub_const c
  have continuousF : ContinuousOn f (Icc s₁ s₂) := fun σ hσ =>
    (derivative σ hσ).continuousAt.continuousWithinAt
  have slice := almost_flat_slice_continuous fermi.smoothJ.continuous t
  let B : ℝ → ℝ := fun σ => A / t * almostFlatLevelLength J s₁ σ t
  have derivB : ∀ σ, HasDerivAt B (A / t * J (polarParameterCLM (t, σ))) σ :=
    fun σ => (slice.integral_hasStrictDerivAt s₁ σ).hasDerivAt.const_mul (A / t)
  have start : ‖f s₁‖ ≤ B s₁ := by
    simp only [f, B, hc, sub_self, norm_zero, almostFlatLevelLength,
      intervalIntegral.integral_same, mul_zero, le_refl]
  have bound : ∀ σ ∈ Ico s₁ s₂, ‖f' σ‖ ≤ A / t * J (polarParameterCLM (t, σ)) := by
    intro σ hσ
    have hσ' : σ ∈ Icc s₁ s₂ := Ico_subset_Icc_self hσ
    have d := decay σ hσ'
    have Jpos := fermi.positiveJ (polarParameterCLM (t, σ))
    calc ‖f' σ‖ = chartCurvatureScale X (polarParameterCLM (t, σ)) *
          J (polarParameterCLM (t, σ)) := (almost_flat_normal_speed fermi (inW σ hσ')).2
      _ ≤ A / t * J (polarParameterCLM (t, σ)) := by
        apply mul_le_mul_of_nonneg_right _ Jpos.le
        rw [le_div_iff₀ ht]
        linarith
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary continuousF
    (fun σ hσ => (derivative σ (Ico_subset_Icc_self hσ)).hasDerivWithinAt) start derivB bound
    (right_mem_Icc.mpr hs)

/-- **(II.1.30), the oscillation of the normal (A7).** On a box `[t₀, t₁] × [s₀, s₁] ⊆ W`
(`t₀ > 0`) with `re z · κ(z) ≤ A` and base level length `ℓ(t₀) ≤ Λ t₀`, the unit normal
oscillates by at most `A (Λ + 2 log (t₁ / t₀))`. -/
theorem almost_flat_fermi_normal_oscillation {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {t₀ t₁ s₀ s₁ A Λ : ℝ} (ht₀ : 0 < t₀)
    (inW : Icc t₀ t₁ ×ℂ Icc s₀ s₁ ⊆ W)
    (decay : ∀ z ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁, z.re * chartCurvatureScale X z ≤ A)
    (length : almostFlatLevelLength J s₀ s₁ t₀ ≤ Λ * t₀) :
    ∀ z ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁, ∀ z' ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁,
      ‖euclideanUnitChartNormal X z - euclideanUnitChartNormal X z'‖ ≤
        A * (Λ + 2 * Real.log (t₁ / t₀)) := by
  intro z hz z' hz'
  rw [Complex.mem_reProdIm] at hz hz'
  have member : ∀ τ ∈ Icc t₀ t₁, ∀ σ ∈ Icc s₀ s₁, polarParameterCLM (τ, σ) ∈ W := by
    intro τ hτ σ hσ
    apply inW
    rw [Complex.mem_reProdIm, polarParameterCLM_re, polarParameterCLM_im]
    exact ⟨hτ, hσ⟩
  have decayAt : ∀ τ ∈ Icc t₀ t₁, ∀ σ ∈ Icc s₀ s₁,
      τ * chartCurvatureScale X (polarParameterCLM (τ, σ)) ≤ A := by
    intro τ hτ σ hσ
    have := decay (polarParameterCLM (τ, σ)) (by
      rw [Complex.mem_reProdIm, polarParameterCLM_re, polarParameterCLM_im]
      exact ⟨hτ, hσ⟩)
    rwa [polarParameterCLM_re] at this
  have Anonneg : 0 ≤ A := by
    have := decayAt t₀ ⟨le_rfl, hz.1.1.trans hz.1.2⟩ z.im hz.2
    have κ := almost_flat_normal_scale_nonneg X (polarParameterCLM (t₀, z.im))
    nlinarith
  have identify : ∀ w : ℂ, polarParameterCLM (w.re, w.im) = w := fun w =>
    Complex.ext (polarParameterCLM_re w.re w.im) (polarParameterCLM_im w.re w.im)
  -- the two rays down to the base level `t₀`
  have rayPart : ∀ w : ℂ, w.re ∈ Icc t₀ t₁ → w.im ∈ Icc s₀ s₁ →
      ‖euclideanUnitChartNormal X w -
        euclideanUnitChartNormal X (polarParameterCLM (t₀, w.im))‖ ≤
        A * Real.log (t₁ / t₀) := by
    intro w hre him
    have ray := almost_flat_fermi_normal_ray fermi (s := w.im) ht₀ hre.1
      (fun τ hτ => member τ ⟨hτ.1, hτ.2.trans hre.2⟩ w.im him)
      (fun τ hτ => decayAt τ ⟨hτ.1, hτ.2.trans hre.2⟩ w.im him)
    rw [identify w] at ray
    refine ray.trans (mul_le_mul_of_nonneg_left ?_ Anonneg)
    exact Real.log_le_log (div_pos (ht₀.trans_le hre.1) ht₀)
      (div_le_div_of_nonneg_right hre.2 ht₀.le)
  -- the level arc at height `t₀`
  have levelPart : ∀ σ₁ ∈ Icc s₀ s₁, ∀ σ₂ ∈ Icc s₀ s₁, σ₁ ≤ σ₂ →
      ‖euclideanUnitChartNormal X (polarParameterCLM (t₀, σ₂)) -
        euclideanUnitChartNormal X (polarParameterCLM (t₀, σ₁))‖ ≤ A * Λ := by
    intro σ₁ hσ₁ σ₂ hσ₂ hσ
    have t₀mem : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, hz.1.1.trans hz.1.2⟩
    have level := almost_flat_fermi_normal_level fermi (t := t₀) ht₀ hσ
      (fun σ hσ' => member t₀ t₀mem σ ⟨hσ₁.1.trans hσ'.1, hσ'.2.trans hσ₂.2⟩)
      (fun σ hσ' => decayAt t₀ t₀mem σ ⟨hσ₁.1.trans hσ'.1, hσ'.2.trans hσ₂.2⟩)
    have slice := almost_flat_slice_continuous fermi.smoothJ.continuous t₀
    have sub : almostFlatLevelLength J σ₁ σ₂ t₀ ≤ almostFlatLevelLength J s₀ s₁ t₀ := by
      unfold almostFlatLevelLength
      apply intervalIntegral.integral_mono_interval hσ₁.1 hσ hσ₂.2
      · exact Eventually.of_forall fun σ => (fermi.positiveJ _).le
      · exact slice.intervalIntegrable s₀ s₁
    calc _ ≤ A / t₀ * almostFlatLevelLength J σ₁ σ₂ t₀ := level
      _ ≤ A / t₀ * (Λ * t₀) :=
        mul_le_mul_of_nonneg_left (sub.trans length) (div_nonneg Anonneg ht₀.le)
      _ = A * Λ := by field_simp
  have first := rayPart z hz.1 hz.2
  have third := rayPart z' hz'.1 hz'.2
  have second : ‖euclideanUnitChartNormal X (polarParameterCLM (t₀, z.im)) -
      euclideanUnitChartNormal X (polarParameterCLM (t₀, z'.im))‖ ≤ A * Λ := by
    rcases le_total z'.im z.im with order | order
    · exact levelPart z'.im hz'.2 z.im hz.2 order
    · rw [norm_sub_rev]
      exact levelPart z.im hz.2 z'.im hz'.2 order
  have tri1 := norm_sub_le_norm_sub_add_norm_sub (euclideanUnitChartNormal X z)
    (euclideanUnitChartNormal X (polarParameterCLM (t₀, z.im))) (euclideanUnitChartNormal X z')
  have tri2 := norm_sub_le_norm_sub_add_norm_sub
    (euclideanUnitChartNormal X (polarParameterCLM (t₀, z.im)))
    (euclideanUnitChartNormal X (polarParameterCLM (t₀, z'.im))) (euclideanUnitChartNormal X z')
  have third' : ‖euclideanUnitChartNormal X (polarParameterCLM (t₀, z'.im)) -
      euclideanUnitChartNormal X z'‖ ≤ A * Real.log (t₁ / t₀) := by
    rw [norm_sub_rev]
    exact third
  have total : A * Real.log (t₁ / t₀) + A * Λ + A * Real.log (t₁ / t₀) =
      A * (Λ + 2 * Real.log (t₁ / t₀)) := by ring
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_normal_level_param_hasDerivAt
#print axioms TwoAxisHelicoid.almost_flat_normal_injective
#print axioms TwoAxisHelicoid.almost_flat_normal_speed
#print axioms TwoAxisHelicoid.almost_flat_normal_differentiableAt
#print axioms TwoAxisHelicoid.almost_flat_fermi_normal_ray
#print axioms TwoAxisHelicoid.almost_flat_fermi_normal_level
#print axioms TwoAxisHelicoid.almost_flat_fermi_normal_oscillation
