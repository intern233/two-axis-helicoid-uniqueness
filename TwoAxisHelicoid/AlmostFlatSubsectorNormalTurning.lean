import TwoAxisHelicoid.AlmostFlatSubsectorNormalFrame
import TwoAxisHelicoid.AlmostFlatSubsectorNormalLift

/-!
# CM I §II.1, step T8 (A7): the turning lift of the projected conormal

CM I (II.1.31): after a rotation, the projection of the base curve `γ̂` of the selected subsector
is locally convex with total curvature at least `7π`, and each ray is almost straight. In the
parameter strip this becomes `almost_flat_fermi_level_turning`: fix an oriented orthonormal
frame `u₁, u₂, ν = u₁ × u₂` such that the unit normal is `δ`-close to `ν` along the base level
`t = t₀` (from the oscillation bound (II.1.30)) and the decay `re z · κ(z) ≤ A` (II.1.29) holds
on the box `[t₀, t₁] × [s₀, s₁]`. Then the projected conormal `Π X_t` has a continuous angle
`β(s)` along the base level such that
* every ray direction `Π X_t(t + s i)` is within `A log (t / t₀) + δ²` of `e^{i β(s)}`;
* `β` turns by at least `(1 - 2δ) ∫ k_g - 2δ (A / t₀) ℓ(t₀)` along the base level, where
  `∫ k_g = almostFlatLevelCurvature J s₀ s₁ t₀` is the level total geodesic curvature
  (prescribed by the selection (II.1.27)) and `ℓ(t₀)` the level length.

These are the `ray`, `continuousβ` and `turning` inputs of the planar ray-sheet lemma (T9).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix MeasureTheory
open scoped ContDiff Topology Interval

/-- The differential of the projected surface `Π ∘ X` is the projected differential. -/
theorem almost_flat_normal_projection_fderiv {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (u₁ u₂ : Fin 3 → ℝ) (v : ℂ) :
    fderiv ℝ (fun w => almostFlatNormalProjection u₁ u₂ (X w)) z v =
      almostFlatNormalProjection u₁ u₂ (fderiv ℝ X z v) := by
  show fderiv ℝ (⇑(almostFlatNormalProjection u₁ u₂) ∘ X) z v = _
  rw [((almostFlatNormalProjection u₁ u₂).hasFDerivAt.comp z hX.hasFDerivAt).fderiv]
  rfl

/-- Rays of a Fermi strip have unit speed, so `|X(t₂ + s i) - X(t₁ + s i)| ≤ t₂ - t₁`. -/
theorem almost_flat_fermi_ray_displacement {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {s t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (inW : ∀ τ ∈ Icc t₁ t₂, polarParameterCLM (τ, s) ∈ W) :
    ‖coordinateToEuclidean (X (polarParameterCLM (t₂, s)) - X (polarParameterCLM (t₁, s)))‖ ≤
      t₂ - t₁ := by
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => coordinateToEuclidean (X (polarParameterCLM (τ, s)))
  have derivative : ∀ τ ∈ Icc t₁ t₂, HasDerivAt f
      (coordinateToEuclidean (fderiv ℝ X (polarParameterCLM (τ, s)) 1)) τ := by
    intro τ hτ
    have hw := inW τ hτ
    have hX : DifferentiableAt ℝ X (polarParameterCLM (τ, s)) :=
      (fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hw)).differentiableAt (by simp)
    exact coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt τ
      (hX.hasFDerivAt.comp_hasDerivAt τ (almost_flat_ray_param_hasDerivAt s τ))
  have speed : ∀ τ ∈ Icc t₁ t₂,
      ‖coordinateToEuclidean (fderiv ℝ X (polarParameterCLM (τ, s)) 1)‖ ≤ 1 := by
    intro τ hτ
    have h := almost_flat_normal_norm_sq (fderiv ℝ X (polarParameterCLM (τ, s)) 1)
    rw [(fermi.dot (inW τ hτ)).1] at h
    have := norm_nonneg (coordinateToEuclidean (fderiv ℝ X (polarParameterCLM (τ, s)) 1))
    nlinarith
  have bound := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := f) (fun τ hτ => (derivative τ hτ).hasDerivWithinAt)
    (fun τ hτ => speed τ (Ico_subset_Icc_self hτ)) t₂ (right_mem_Icc.mpr ht)
  rw [one_mul] at bound
  simpa only [f, map_sub] using bound

/-- The Fermi frame at a base point is an admissible projection frame for the turning lemma:
`u₁ = X_t`, `u₂ = X_s / J` are orthonormal and `u₁ × u₂` is the unit normal there. -/
theorem almost_flat_normal_base_frame {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ} {L R : ℝ}
    (fermi : AlmostFlatFermiSurface X J W L R) {z₀ : ℂ} (hz : z₀ ∈ W) :
    fderiv ℝ X z₀ 1 ⬝ᵥ fderiv ℝ X z₀ 1 = 1 ∧
      ((J z₀)⁻¹ • fderiv ℝ X z₀ I) ⬝ᵥ ((J z₀)⁻¹ • fderiv ℝ X z₀ I) = 1 ∧
      fderiv ℝ X z₀ 1 ⬝ᵥ ((J z₀)⁻¹ • fderiv ℝ X z₀ I) = 0 ∧
      coordinateToEuclidean (fderiv ℝ X z₀ 1 ⨯₃ ((J z₀)⁻¹ • fderiv ℝ X z₀ I)) =
        euclideanUnitChartNormal X z₀ := by
  obtain ⟨dAA, dAB, dBB⟩ := fermi.dot hz
  have Jne : J z₀ ≠ 0 := (fermi.positiveJ z₀).ne'
  refine ⟨dAA, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, dBB, smul_eq_mul, smul_eq_mul]
    field_simp
  · rw [dotProduct_smul, dAB, smul_zero]
  · have cross : fderiv ℝ X z₀ 1 ⨯₃ ((J z₀)⁻¹ • fderiv ℝ X z₀ I) =
        (J z₀)⁻¹ • (fderiv ℝ X z₀ 1 ⨯₃ fderiv ℝ X z₀ I) :=
      map_smul (crossProduct (fderiv ℝ X z₀ 1)) _ _
    rw [cross, almost_flat_normal_euclidean fermi hz]

/-- **The turning lift (A7, T8).** Along the base level `t₀` of a box `[t₀, t₁] × [s₀, s₁] ⊆ W`
whose unit normals there are `δ`-close to `ν = u₁ × u₂` (`δ ≤ 1/2`), with `∂_t J ≥ 0` on the
base level and `re z · κ(z) ≤ A` on the box, the projected conormal has a continuous angle `β`
with `|Π X_t(t + s i) - e^{iβ(s)}| ≤ A log (t / t₀) + δ²` on the box and
`β s₁ - β s₀ ≥ (1 - 2δ) ∫ k_g - 2δ (A / t₀) ℓ(t₀)`. -/
theorem almost_flat_fermi_level_turning {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {u₁ u₂ : Fin 3 → ℝ}
    (h₁ : u₁ ⬝ᵥ u₁ = 1) (h₂ : u₂ ⬝ᵥ u₂ = 1) (h₁₂ : u₁ ⬝ᵥ u₂ = 0)
    {t₀ t₁ s₀ s₁ δ A : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (hs : s₀ ≤ s₁) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 2) (inW : Icc t₀ t₁ ×ℂ Icc s₀ s₁ ⊆ W)
    (close : ∀ s ∈ Icc s₀ s₁, ‖euclideanUnitChartNormal X (polarParameterCLM (t₀, s)) -
      coordinateToEuclidean (u₁ ⨯₃ u₂)‖ ≤ δ)
    (convex : ∀ s ∈ Icc s₀ s₁, 0 ≤ radialPartial J (polarParameterCLM (t₀, s)))
    (decay : ∀ z ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁, z.re * chartCurvatureScale X z ≤ A) :
    ∃ β : ℝ → ℝ, ContinuousOn β (Icc s₀ s₁) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁,
        ‖almostFlatNormalProjection u₁ u₂ (fderiv ℝ X (polarParameterCLM (t, s)) 1) -
          Complex.exp ((β s : ℂ) * I)‖ ≤ A * Real.log (t / t₀) + δ ^ 2) ∧
      (1 - 2 * δ) * almostFlatLevelCurvature J s₀ s₁ t₀ -
          2 * δ * (A / t₀) * almostFlatLevelLength J s₀ s₁ t₀ ≤ β s₁ - β s₀ := by
  have member : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁, polarParameterCLM (t, s) ∈ W := by
    intro t ht s hs
    apply inW
    rw [Complex.mem_reProdIm, polarParameterCLM_re, polarParameterCLM_im]
    exact ⟨ht, hs⟩
  have t₀mem : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht⟩
  have decayAt : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁,
      t * chartCurvatureScale X (polarParameterCLM (t, s)) ≤ A := by
    intro t ht s hs
    have := decay (polarParameterCLM (t, s)) (by
      rw [Complex.mem_reProdIm, polarParameterCLM_re, polarParameterCLM_im]
      exact ⟨ht, hs⟩)
    rwa [polarParameterCLM_re] at this
  let P : ℝ → ℂ := fun s =>
    almostFlatNormalProjection u₁ u₂ (fderiv ℝ X (polarParameterCLM (t₀, s)) 1)
  let P' : ℝ → ℂ := fun s => almostFlatNormalProjection u₁ u₂
    (fderiv ℝ (fun w => fderiv ℝ X w 1) (polarParameterCLM (t₀, s)) I)
  have derivative : ∀ s ∈ Icc s₀ s₁, HasDerivAt P (P' s) s := by
    intro s hs
    have hw := member t₀ t₀mem s hs
    have hX : ContDiffAt ℝ 2 X (polarParameterCLM (t₀, s)) :=
      (fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hw)).of_le (by norm_num)
    have hY : ContDiffAt ℝ 1 (fun w => fderiv ℝ X w 1) (polarParameterCLM (t₀, s)) :=
      (hX.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hg := (hY.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      (almost_flat_normal_level_param_hasDerivAt t₀ s)
    exact (almostFlatNormalProjection u₁ u₂).hasFDerivAt.comp_hasDerivAt s hg
  have continuous' : ContinuousOn P' (Icc s₀ s₁) := by
    intro s hs
    have hw := member t₀ t₀mem s hs
    have hX : ContDiffAt ℝ 3 X (polarParameterCLM (t₀, s)) :=
      (fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hw)).of_le (by norm_num)
    have hY : ContDiffAt ℝ 2 (fun w => fderiv ℝ X w 1) (polarParameterCLM (t₀, s)) :=
      (hX.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have hYY : ContinuousAt (fderiv ℝ (fun w => fderiv ℝ X w 1)) (polarParameterCLM (t₀, s)) :=
      (hY.fderiv_right (m := 1) (by norm_num)).continuousAt
    have level : ContinuousAt (fun σ : ℝ => polarParameterCLM (t₀, σ)) s :=
      (almost_flat_normal_level_param_hasDerivAt t₀ s).continuousAt
    have comp : ContinuousAt
        (fun σ : ℝ => fderiv ℝ (fun w => fderiv ℝ X w 1) (polarParameterCLM (t₀, σ))) s :=
      ContinuousAt.comp (g := fderiv ℝ (fun w => fderiv ℝ X w 1))
        (f := fun σ : ℝ => polarParameterCLM (t₀, σ)) hYY level
    exact ((almostFlatNormalProjection u₁ u₂).continuous.continuousAt.comp
      (comp.clm_apply continuousAt_const)).continuousWithinAt
  have pointwise : ∀ s ∈ Icc s₀ s₁,
      1 - δ ^ 2 ≤ Complex.normSq (P s) ∧ Complex.normSq (P s) ≤ 1 ∧
        radialPartial J (polarParameterCLM (t₀, s)) * (1 - 2 * δ) -
          2 * δ * (chartCurvatureScale X (polarParameterCLM (t₀, s)) *
            J (polarParameterCLM (t₀, s))) ≤ (P' s / P s).im := by
    intro s hs
    obtain ⟨low, high, -, turn⟩ := almost_flat_fermi_projection_turning fermi
      (member t₀ t₀mem s hs) h₁ h₂ h₁₂ hδ hδ' (close s hs) (convex s hs)
    exact ⟨low, high, turn⟩
  have δsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have nonzero : ∀ s ∈ Icc s₀ s₁, P s ≠ 0 := by
    intro s hs zero
    have := (pointwise s hs).1
    rw [zero, map_zero] at this
    linarith
  obtain ⟨β, βcont, βform, βinc⟩ := almost_flat_normal_angle_lift hs derivative continuous' nonzero
  refine ⟨β, βcont, ?_, ?_⟩
  · intro t ht s hs
    have tri := norm_sub_le_norm_sub_add_norm_sub
      (almostFlatNormalProjection u₁ u₂ (fderiv ℝ X (polarParameterCLM (t, s)) 1)) (P s)
      (Complex.exp ((β s : ℂ) * I))
    have rayPart : ‖almostFlatNormalProjection u₁ u₂ (fderiv ℝ X (polarParameterCLM (t, s)) 1) -
        P s‖ ≤ A * Real.log (t / t₀) := by
      have ray := almost_flat_fermi_ray_direction fermi (s := s) ht₀ ht.1
        (fun τ hτ => member τ ⟨hτ.1, hτ.2.trans ht.2⟩ s hs)
        (fun τ hτ => decayAt τ ⟨hτ.1, hτ.2.trans ht.2⟩ s hs)
      rw [← map_sub]
      exact (almost_flat_normal_projection_norm_le h₁ h₂ h₁₂ _).trans ray
    have anglePart : ‖P s - Complex.exp ((β s : ℂ) * I)‖ ≤ δ ^ 2 := by
      obtain ⟨low, high, -⟩ := pointwise s hs
      have normSq_eq : ‖P s‖ ^ 2 = Complex.normSq (P s) := Complex.sq_norm _
      have normLe : ‖P s‖ ≤ 1 := by
        apply (sq_le_one_iff₀ (norm_nonneg _)).mp
        rw [normSq_eq]
        exact high
      have diff : P s - Complex.exp ((β s : ℂ) * I) =
          ((‖P s‖ : ℂ) - 1) * Complex.exp ((β s : ℂ) * I) := by
        conv_lhs => rw [βform s hs]
        ring
      rw [diff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have cast : ((‖P s‖ : ℂ) - 1) = ((‖P s‖ - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [cast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have : ‖P s‖ ^ 2 ≤ ‖P s‖ := by nlinarith [norm_nonneg (P s)]
      linarith
    linarith
  · rw [βinc]
    have slice := almost_flat_slice_continuous fermi.smoothJ.continuous t₀
    have sliceK := almost_flat_slice_continuous (radialPartial_smooth fermi.smoothJ).continuous t₀
    have lowerIntegral : (∫ s in s₀..s₁, ((1 - 2 * δ) *
        radialPartial J (polarParameterCLM (t₀, s)) -
          (2 * δ * (A / t₀)) * J (polarParameterCLM (t₀, s)))) =
        (1 - 2 * δ) * almostFlatLevelCurvature J s₀ s₁ t₀ -
          2 * δ * (A / t₀) * almostFlatLevelLength J s₀ s₁ t₀ := by
      rw [intervalIntegral.integral_sub ((sliceK.intervalIntegrable _ _).const_mul _)
        ((slice.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      rfl
    rw [← lowerIntegral]
    apply intervalIntegral.integral_mono_on hs
    · exact ((continuous_const.mul sliceK).sub (continuous_const.mul slice)).intervalIntegrable _ _
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs]
      exact Complex.continuous_im.comp_continuousOn
        (continuous'.div (fun s hs => (derivative s hs).continuousAt.continuousWithinAt) nonzero)
    · intro s hs
      have turn := (pointwise s hs).2.2
      have κbound : chartCurvatureScale X (polarParameterCLM (t₀, s)) ≤ A / t₀ := by
        rw [le_div_iff₀ ht₀]
        linarith [decayAt t₀ t₀mem s hs]
      have Jpos := fermi.positiveJ (polarParameterCLM (t₀, s))
      have step : 2 * δ * (chartCurvatureScale X (polarParameterCLM (t₀, s)) *
          J (polarParameterCLM (t₀, s))) ≤ 2 * δ * (A / t₀) * J (polarParameterCLM (t₀, s)) := by
        have := mul_le_mul_of_nonneg_right κbound Jpos.le
        nlinarith
      linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_normal_projection_fderiv
#print axioms TwoAxisHelicoid.almost_flat_fermi_ray_displacement
#print axioms TwoAxisHelicoid.almost_flat_normal_base_frame
#print axioms TwoAxisHelicoid.almost_flat_fermi_level_turning
