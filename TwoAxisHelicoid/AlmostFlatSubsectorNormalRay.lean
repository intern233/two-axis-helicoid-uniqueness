import TwoAxisHelicoid.AlmostFlatSubsectorNormalGauss

/-!
# CM I §II.1, step T8 (A7): ray acceleration and ray straightness

For a Fermi-parametrized minimal strip (`AlmostFlatFermiSurface X J W L R`) the rays
`t ↦ X(t + s i)` are unit-speed curves whose acceleration is normal to the surface:
`X_tt ⊥ X_t, X_s`, so `X_tt = (L̃ / J²) C` and `‖X_tt‖ = |L̃| / J ≤ κ`, because
`κ² J⁴ = M̃² + J² L̃²` (`almost_flat_normal_scale_sq`).
* `almost_flat_fermi_ray_acceleration`: `‖X_tt‖ ≤ κ`;
* `almost_flat_fermi_level_acceleration`: the conormal `X_t` turns along a level curve as
  `X_ts = (∂_t J / J) X_s + (M̃ / J²) C`, i.e. `‖X_ts - k_g X_s‖ ≤ κ J` with `k_g = ∂_t J / J`;
* `almost_flat_fermi_ray_direction`: if `τ κ(τ + s i) ≤ A` on `[t₁, t₂]`, the ray direction
  moves by at most `A log (t₂ / t₁)`, the ray straightness of T8.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix
open scoped ContDiff Topology

theorem almost_flat_normal_scale_nonneg (X : ℂ → Fin 3 → ℝ) (z : ℂ) :
    0 ≤ chartCurvatureScale X z :=
  Real.sqrt_nonneg _

/-- **Ray acceleration (A7).** The acceleration of a ray of a Fermi strip is bounded by the
principal curvature: `‖X_tt‖ ≤ κ`. -/
theorem almost_flat_fermi_ray_acceleration {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    ‖coordinateToEuclidean (fderiv ℝ (fun w => fderiv ℝ X w 1) z 1)‖ ≤
      chartCurvatureScale X z := by
  have hX3 : ContDiffAt ℝ 3 X z :=
    (fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hz)).of_le (by norm_num)
  rw [almost_flat_normal_partial hX3 1 1]
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  obtain ⟨ttA, ttB, -, -⟩ := almost_flat_normal_frame fermi hz
  have gram := almost_flat_gram_identity (fderiv ℝ X z 1) (fderiv ℝ X z I)
    (fderiv ℝ (fderiv ℝ X) z 1 1) (fderiv ℝ (fderiv ℝ X) z 1 1)
  rw [almost_flat_normal_cross_sq fermi hz, dAA, dBB, dAB, ttA, ttB] at gram
  have scale := almost_flat_normal_scale_sq fermi hz
  have Jpos := fermi.positiveJ z
  have κnonneg := almost_flat_normal_scale_nonneg X z
  apply (sq_le_sq₀ (norm_nonneg _) κnonneg).mp
  rw [almost_flat_normal_norm_sq]
  generalize fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ fderiv ℝ (fderiv ℝ X) z 1 1 = q at gram ⊢
  generalize fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) = l at gram scale
  generalize fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) = m at scale
  generalize chartCurvatureScale X z = k at scale κnonneg ⊢
  generalize J z = j at gram scale Jpos
  have hq : j ^ 2 * q = l ^ 2 := by linear_combination gram
  have j2 : 0 < j ^ 2 := by positivity
  have bound : j ^ 2 * (j ^ 2 * q) ≤ j ^ 2 * (j ^ 2 * k ^ 2) := by
    nlinarith [sq_nonneg m]
  have := le_of_mul_le_mul_left bound j2
  exact le_of_mul_le_mul_left this j2

/-- **The turning of the conormal along a level (A7).** `X_ts = k_g X_s + (M̃ / J²) C` with
`k_g = ∂_t J / J`, so `‖X_ts - k_g X_s‖ ≤ κ J`. -/
theorem almost_flat_fermi_level_acceleration {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    ‖coordinateToEuclidean (fderiv ℝ (fun w => fderiv ℝ X w 1) z I -
        (radialPartial J z / J z) • fderiv ℝ X z I)‖ ≤ chartCurvatureScale X z * J z := by
  have hX3 : ContDiffAt ℝ 3 X z :=
    (fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hz)).of_le (by norm_num)
  have symm : fderiv ℝ (fderiv ℝ X) z I 1 = fderiv ℝ (fderiv ℝ X) z 1 I :=
    ((fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq I 1
  rw [almost_flat_normal_partial hX3 I 1, symm]
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  obtain ⟨-, -, tsA, tsB⟩ := almost_flat_normal_frame fermi hz
  have gram := almost_flat_gram_identity (fderiv ℝ X z 1) (fderiv ℝ X z I)
    (fderiv ℝ (fderiv ℝ X) z 1 I) (fderiv ℝ (fderiv ℝ X) z 1 I)
  rw [almost_flat_normal_cross_sq fermi hz, dAA, dBB, dAB, tsA, tsB] at gram
  have scale := almost_flat_normal_scale_sq fermi hz
  have Jpos := fermi.positiveJ z
  have κnonneg := almost_flat_normal_scale_nonneg X z
  have expand : (fderiv ℝ (fderiv ℝ X) z 1 I - (radialPartial J z / J z) • fderiv ℝ X z I) ⬝ᵥ
      (fderiv ℝ (fderiv ℝ X) z 1 I - (radialPartial J z / J z) • fderiv ℝ X z I) =
      fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ fderiv ℝ (fderiv ℝ X) z 1 I - radialPartial J z ^ 2 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (fderiv ℝ X z I) (fderiv ℝ (fderiv ℝ X) z 1 I), tsB, dBB]
    field_simp
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg κnonneg Jpos.le)).mp
  rw [almost_flat_normal_norm_sq, expand]
  generalize fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ fderiv ℝ (fderiv ℝ X) z 1 I = q at gram ⊢
  generalize fderiv ℝ (fderiv ℝ X) z 1 1 ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) = l at scale
  generalize fderiv ℝ (fderiv ℝ X) z 1 I ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) = m at gram scale
  generalize chartCurvatureScale X z = k at scale κnonneg ⊢
  generalize radialPartial J z = p at gram ⊢
  generalize J z = j at gram scale Jpos ⊢
  have hq : j ^ 2 * (q - p ^ 2) = m ^ 2 := by linear_combination gram
  have j2 : 0 < j ^ 2 := by positivity
  have bound : j ^ 2 * (q - p ^ 2) ≤ j ^ 2 * (k * j) ^ 2 := by
    rw [hq]
    nlinarith [sq_nonneg l, sq_nonneg j, mul_nonneg (sq_nonneg j) (sq_nonneg l)]
  exact le_of_mul_le_mul_left bound j2

/-- **Ray straightness (A7).** If `τ κ(τ + s i) ≤ A` along the ray segment `[t₁, t₂]` (`t₁ > 0`),
then the ray direction moves by at most `A log (t₂ / t₁)`. -/
theorem almost_flat_fermi_ray_direction {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {s t₁ t₂ A : ℝ} (ht₁ : 0 < t₁)
    (ht : t₁ ≤ t₂) (inW : ∀ τ ∈ Icc t₁ t₂, polarParameterCLM (τ, s) ∈ W)
    (decay : ∀ τ ∈ Icc t₁ t₂, τ * chartCurvatureScale X (polarParameterCLM (τ, s)) ≤ A) :
    ‖coordinateToEuclidean (fderiv ℝ X (polarParameterCLM (t₂, s)) 1 -
        fderiv ℝ X (polarParameterCLM (t₁, s)) 1)‖ ≤ A * Real.log (t₂ / t₁) := by
  set c := fderiv ℝ X (polarParameterCLM (t₁, s)) 1 with hc
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ =>
    coordinateToEuclidean (fderiv ℝ X (polarParameterCLM (τ, s)) 1 - c)
  let f' : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ =>
    coordinateToEuclidean (fderiv ℝ (fun w => fderiv ℝ X w 1) (polarParameterCLM (τ, s)) 1)
  have derivative : ∀ τ ∈ Icc t₁ t₂, HasDerivAt f (f' τ) τ := by
    intro τ hτ
    have hw := inW τ hτ
    have hX : ContDiffAt ℝ 2 X (polarParameterCLM (τ, s)) :=
      (fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hw)).of_le (by norm_num)
    have hY : ContDiffAt ℝ 1 (fun w => fderiv ℝ X w 1) (polarParameterCLM (τ, s)) :=
      (hX.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hg := (hY.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt τ
      (almost_flat_ray_param_hasDerivAt s τ)
    exact coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt τ (hg.sub_const c)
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
    simp only [f, B, hc, sub_self, map_zero, norm_zero, mul_zero, le_refl]
  have bound : ∀ τ ∈ Ico t₁ t₂, ‖f' τ‖ ≤ A * τ⁻¹ := by
    intro τ hτ
    have hτ' : τ ∈ Icc t₁ t₂ := Ico_subset_Icc_self hτ
    have acceleration := almost_flat_fermi_ray_acceleration fermi (inW τ hτ')
    have τpos : 0 < τ := ht₁.trans_le hτ.1
    have d := decay τ hτ'
    calc ‖f' τ‖ ≤ chartCurvatureScale X (polarParameterCLM (τ, s)) := acceleration
      _ ≤ A * τ⁻¹ := by
        rw [le_mul_inv_iff₀ τpos]
        linarith
  have result := image_norm_le_of_norm_deriv_right_le_deriv_boundary' continuousF
    (fun τ hτ => (derivative τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) start continuousB
    derivB bound (right_mem_Icc.mpr ht)
  simp only [f, B] at result
  rwa [← Real.log_div (ht₁.trans_le ht).ne' ht₁.ne'] at result

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_normal_scale_nonneg
#print axioms TwoAxisHelicoid.almost_flat_fermi_ray_acceleration
#print axioms TwoAxisHelicoid.almost_flat_fermi_level_acceleration
#print axioms TwoAxisHelicoid.almost_flat_fermi_ray_direction
