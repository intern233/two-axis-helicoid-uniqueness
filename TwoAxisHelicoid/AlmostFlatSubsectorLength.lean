import TwoAxisHelicoid.AlmostFlatSubsectorStrip

/-!
# CM I Lemma II.1.1, steps L2–L4 and the Riccati comparisons, in strip form

For the strip metric `dt² + J² ds²` (`t = re`, `s = im`) with potential
`V = almostFlatPotential J = -2K`:
* (II.1.7) `V J = 2 ∂_t² J` (`almost_flat_potential_jacobi`);
* (II.1.6) `ℓ′ = ∫ ∂_t J`, the level total geodesic curvature
  (`almost_flat_level_length_hasDerivAt`);
* the derivative of the level total geodesic curvature is half the level
  potential (`almost_flat_level_curvature_hasDerivAt`), integrated in
  `almost_flat_level_curvature_eq`;
* (II.1.8) `ℓ(t) = ℓ(0) + t ℓ′(0) + ½ ∫₀ᵗ K̄` (`almost_flat_level_length_taylor`);
* monotonicity of the level curvature and of `ℓ` when `V ≥ 0`;
* the Riccati bounds along a ray: `∂_t J ≤ (1/t + a) J` when `V ≤ 2a²`
  (`almost_flat_riccati_upper`), and (II.1.26)
  `J ≤ (J(0)/∂_tJ(0) + t) ∂_t J` when `V ≥ 0` (`almost_flat_riccati_lower`);
* the convexity bound `J(t) ≥ J(0) + t ∂_tJ(0)` (`almost_flat_ray_lower`);
* short-time bounds for `ℓ` and `K̄` when `V ≤ 2b²` and `bT ≤ 1`;
* the twofold integration by parts behind (II.1.16)–(II.1.17).

All statements are one-variable calculus; no embedding is used.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology

/-- (II.1.7): the strip potential is `2 ∂_t² J / J`. -/
theorem almost_flat_potential_jacobi {J : ℂ → ℝ} (smooth : ContDiff ℝ 2 J)
    (positive : ∀ z, 0 < J z) (z : ℂ) :
    almostFlatPotential J z * J z = 2 * radialPartial (radialPartial J) z := by
  have h := polar_diagonal_curvature_density smooth positive z
  unfold almostFlatPotential radialPartial
  linear_combination (-2) * h

theorem almost_flat_potential_eq {J : ℂ → ℝ} (smooth : ContDiff ℝ 2 J)
    (positive : ∀ z, 0 < J z) (z : ℂ) :
    almostFlatPotential J z = 2 * radialPartial (radialPartial J) z / J z := by
  rw [eq_div_iff (positive z).ne']
  exact almost_flat_potential_jacobi smooth positive z

theorem almost_flat_potential_smooth {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) : ContDiff ℝ ∞ (almostFlatPotential J) := by
  have equal : almostFlatPotential J = fun z => 2 * radialPartial (radialPartial J) z / J z :=
    funext (almost_flat_potential_eq (smooth.of_le (by norm_num)) positive)
  rw [equal]
  exact (contDiff_const.mul (radialPartial_smooth (radialPartial_smooth smooth))).div smooth
    (fun z => (positive z).ne')

/-- The parameter ray `τ ↦ τ + s i` has unit speed. -/
theorem almost_flat_ray_param_hasDerivAt (s τ : ℝ) :
    HasDerivAt (fun τ : ℝ => polarParameterCLM (τ, s)) 1 τ := by
  have h : HasDerivAt (fun τ : ℝ => (τ : ℂ) + (s : ℂ) * I) 1 τ := by
    simpa using ((hasDerivAt_id τ).ofReal_comp).add_const ((s : ℂ) * I)
  convert h using 1
  funext τ
  simp

/-- Differentiation along a parameter ray is the radial partial. -/
theorem almost_flat_ray_hasDerivAt {G : ℂ → ℝ} (differentiable : Differentiable ℝ G)
    (s τ : ℝ) :
    HasDerivAt (fun τ : ℝ => G (polarParameterCLM (τ, s)))
      (radialPartial G (polarParameterCLM (τ, s))) τ := by
  exact ((differentiable (polarParameterCLM (τ, s))).hasFDerivAt).comp_hasDerivAt τ
    (almost_flat_ray_param_hasDerivAt s τ)

theorem almost_flat_level_integral_continuous {G : ℂ → ℝ} (continuous : Continuous G)
    (s₁ s₂ : ℝ) : Continuous fun t : ℝ => ∫ s in s₁..s₂, G (polarParameterCLM (t, s)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous.comp (polarParameterCLM.continuous.comp continuous_id)

theorem almost_flat_level_length_smooth {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J) (s₁ s₂ : ℝ) :
    ContDiff ℝ ∞ (almostFlatLevelLength J s₁ s₂) :=
  smooth_compact_parameter_integral (smooth.comp polarParameterCLM.contDiff) s₁ s₂

theorem almostFlatLevelCurvature_eq_length (J : ℂ → ℝ) (s₁ s₂ : ℝ) :
    almostFlatLevelCurvature J s₁ s₂ = almostFlatLevelLength (radialPartial J) s₁ s₂ := rfl

theorem almost_flat_level_curvature_smooth {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (s₁ s₂ : ℝ) : ContDiff ℝ ∞ (almostFlatLevelCurvature J s₁ s₂) :=
  almost_flat_level_length_smooth (radialPartial_smooth smooth) s₁ s₂

/-- (II.1.6): `ℓ′(t) = ∫ ∂_t J(t, s) ds`. -/
theorem almost_flat_level_length_hasDerivAt {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (s₁ s₂ t : ℝ) :
    HasDerivAt (almostFlatLevelLength J s₁ s₂) (almostFlatLevelCurvature J s₁ s₂ t) t := by
  let F : ℝ × ℝ → ℝ := J ∘ polarParameterCLM
  have smoothF : ContDiff ℝ ∞ F := smooth.comp polarParameterCLM.contDiff
  let D := fun s : ℝ => (fderiv ℝ F (t, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have continuousD : Continuous D :=
    (((contDiff_infty_iff_fderiv.mp smoothF).2).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have derivative := (compact_interval_integral_hasFDerivAt
    (smoothF.of_le (by simp)) s₁ s₂ t).hasDerivAt
  have partialValue (s : ℝ) : D s 1 = radialPartial J (polarParameterCLM (t, s)) := by
    have chain : fderiv ℝ F (t, s) =
        (fderiv ℝ J (polarParameterCLM (t, s))).comp polarParameterCLM :=
      (((smooth.differentiable (by simp)) _).hasFDerivAt.comp (t, s)
        polarParameterCLM.hasFDerivAt).fderiv
    change (fderiv ℝ F (t, s)) ((ContinuousLinearMap.inl ℝ ℝ ℝ) 1) = _
    rw [chain]
    simp [radialPartial, ContinuousLinearMap.comp_apply]
  have value : (∫ s in s₁..s₂, D s) 1 = almostFlatLevelCurvature J s₁ s₂ t := by
    rw [ContinuousLinearMap.intervalIntegral_apply (continuousD.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun s _ => partialValue s)
  rw [value] at derivative
  exact derivative

/-- The level potential `t ↦ ∫ V J ds` is continuous. -/
theorem almost_flat_level_potential_continuous {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) (s₁ s₂ : ℝ) :
    Continuous fun t : ℝ => ∫ s in s₁..s₂,
      almostFlatPotential J (polarParameterCLM (t, s)) * J (polarParameterCLM (t, s)) :=
  almost_flat_level_integral_continuous (G := fun z => almostFlatPotential J z * J z)
    ((almost_flat_potential_smooth smooth positive).continuous.mul smooth.continuous) s₁ s₂

/-- The derivative of the level total geodesic curvature is half the level
potential (integrated (II.1.7)). -/
theorem almost_flat_level_curvature_hasDerivAt {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) (s₁ s₂ t : ℝ) :
    HasDerivAt (almostFlatLevelCurvature J s₁ s₂)
      ((1 / 2) * ∫ s in s₁..s₂, almostFlatPotential J (polarParameterCLM (t, s)) *
        J (polarParameterCLM (t, s))) t := by
  have h := almost_flat_level_length_hasDerivAt (radialPartial_smooth smooth) s₁ s₂ t
  rw [← almostFlatLevelCurvature_eq_length] at h
  convert h using 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only
  rw [almost_flat_potential_jacobi (smooth.of_le (by norm_num)) positive]
  ring

/-- Integrated (II.1.7): `ℓ′(t) = ℓ′(0) + ½ K̄(t)`. -/
theorem almost_flat_level_curvature_eq {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) (s₁ s₂ t : ℝ) :
    almostFlatLevelCurvature J s₁ s₂ t =
      almostFlatLevelCurvature J s₁ s₂ 0 + (1 / 2) * almostFlatTotalCurvature J 0 t s₁ s₂ := by
  have continuousP := (almost_flat_level_potential_continuous smooth positive s₁ s₂).const_smul
    (1 / 2 : ℝ)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ => almost_flat_level_curvature_hasDerivAt smooth positive s₁ s₂ τ)
    (continuousP.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at ftc
  unfold almostFlatTotalCurvature
  linarith

/-- (II.1.8): `ℓ(t) = ℓ(0) + t ℓ′(0) + ½ ∫₀ᵗ K̄`. -/
theorem almost_flat_level_length_taylor {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) (s₁ s₂ t : ℝ) :
    almostFlatLevelLength J s₁ s₂ t = almostFlatLevelLength J s₁ s₂ 0 +
      t * almostFlatLevelCurvature J s₁ s₂ 0 +
      (1 / 2) * ∫ τ in (0:ℝ)..t, almostFlatTotalCurvature J 0 τ s₁ s₂ := by
  have continuousK := (almost_flat_level_curvature_smooth smooth s₁ s₂).continuous
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ => almost_flat_level_length_hasDerivAt smooth s₁ s₂ τ)
    (continuousK.intervalIntegrable 0 t)
  have equal : ∀ τ, almostFlatTotalCurvature J 0 τ s₁ s₂ =
      2 * (almostFlatLevelCurvature J s₁ s₂ τ - almostFlatLevelCurvature J s₁ s₂ 0) := by
    intro τ
    rw [almost_flat_level_curvature_eq smooth positive s₁ s₂ τ]
    ring
  simp_rw [equal]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (continuousK.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
    ftc]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Interval integrals are monotone under a pointwise bound on the open interval. -/
theorem almost_flat_integral_mono_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Ioo a b, f x ≤ g x) : ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  apply intervalIntegral.integral_mono_ae_restrict hab hf hg
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall h)

theorem almost_flat_integral_nonneg_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    0 ≤ ∫ x in a..b, f x := by
  have := almost_flat_integral_mono_Ioo hab intervalIntegrable_const hf h
  simpa using this

/-- The level potential is nonnegative where `V ≥ 0` on the box. -/
theorem almost_flat_level_potential_nonneg {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂)
    (nonneg : ∀ z ∈ almostFlatBox t₁ t₂ s₁ s₂, 0 ≤ almostFlatPotential J z)
    {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    0 ≤ ∫ s in s₁..s₂,
      almostFlatPotential J (polarParameterCLM (t, s)) * J (polarParameterCLM (t, s)) := by
  apply almost_flat_integral_nonneg_Ioo hs
  · exact ((almost_flat_potential_smooth smooth positive).continuous.mul
      smooth.continuous).comp (polarParameterCLM.continuous.comp
        (continuous_const.prodMk continuous_id)) |>.intervalIntegrable _ _
  · intro s hs'
    exact mul_nonneg (nonneg _ (polarParameterCLM_mem_box ht hs')) (positive _).le

/-- When `V ≥ 0`, the level total geodesic curvature is nondecreasing in `t`. -/
theorem almost_flat_level_curvature_monotoneOn {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {s₁ s₂ R : ℝ} (hs : s₁ ≤ s₂)
    (nonneg : ∀ z ∈ almostFlatBox 0 R s₁ s₂, 0 ≤ almostFlatPotential J z) :
    MonotoneOn (almostFlatLevelCurvature J s₁ s₂) (Icc 0 R) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
    (almost_flat_level_curvature_smooth smooth s₁ s₂).continuous.continuousOn
    ((almost_flat_level_curvature_smooth smooth s₁ s₂).differentiable
      (by norm_num)).differentiableOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(almost_flat_level_curvature_hasDerivAt smooth positive s₁ s₂ t).deriv]
  exact mul_nonneg (by norm_num) (almost_flat_level_potential_nonneg smooth positive hs nonneg ht)

/-- When `V ≥ 0` and `ℓ′(0) ≥ 0`, the level length is nondecreasing in `t`. -/
theorem almost_flat_level_length_monotoneOn {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {s₁ s₂ R : ℝ} (hs : s₁ ≤ s₂)
    (nonneg : ∀ z ∈ almostFlatBox 0 R s₁ s₂, 0 ≤ almostFlatPotential J z)
    (convex : 0 ≤ almostFlatLevelCurvature J s₁ s₂ 0) :
    MonotoneOn (almostFlatLevelLength J s₁ s₂) (Icc 0 R) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
    (almost_flat_level_length_smooth smooth s₁ s₂).continuous.continuousOn
    ((almost_flat_level_length_smooth smooth s₁ s₂).differentiable
      (by norm_num)).differentiableOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(almost_flat_level_length_hasDerivAt smooth s₁ s₂ t).deriv]
  have mono := almost_flat_level_curvature_monotoneOn smooth positive hs nonneg
  exact convex.trans (mono ⟨le_rfl, (ht.1.trans ht.2).le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le)

theorem almost_flat_level_length_nonneg {J : ℂ → ℝ} (positive : ∀ z, 0 < J z)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (t : ℝ) : 0 ≤ almostFlatLevelLength J s₁ s₂ t :=
  intervalIntegral.integral_nonneg hs (fun _ _ => (positive _).le)

/-- The total curvature of `[0, t]` is twice the increase of the level
curvature; it is nonnegative when `V ≥ 0`. -/
theorem almost_flat_total_curvature_eq {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) (s₁ s₂ t : ℝ) :
    almostFlatTotalCurvature J 0 t s₁ s₂ =
      2 * (almostFlatLevelCurvature J s₁ s₂ t - almostFlatLevelCurvature J s₁ s₂ 0) := by
  rw [almost_flat_level_curvature_eq smooth positive s₁ s₂ t]
  ring

/-- The first inequality of (II.1.3): `ℓ(0) + t ℓ′(0) ≤ ℓ(t)` when `V ≥ 0`. -/
theorem almost_flat_level_length_lower {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {s₁ s₂ R : ℝ} (hs : s₁ ≤ s₂)
    (nonneg : ∀ z ∈ almostFlatBox 0 R s₁ s₂, 0 ≤ almostFlatPotential J z)
    {t : ℝ} (ht : t ∈ Icc 0 R) :
    almostFlatLevelLength J s₁ s₂ 0 + t * almostFlatLevelCurvature J s₁ s₂ 0 ≤
      almostFlatLevelLength J s₁ s₂ t := by
  rw [almost_flat_level_length_taylor smooth positive s₁ s₂ t]
  have mono := almost_flat_level_curvature_monotoneOn smooth positive hs nonneg
  have integral : 0 ≤ ∫ τ in (0:ℝ)..t, almostFlatTotalCurvature J 0 τ s₁ s₂ := by
    apply intervalIntegral.integral_nonneg ht.1
    intro τ hτ
    rw [almost_flat_total_curvature_eq smooth positive s₁ s₂ τ]
    have := mono ⟨le_rfl, ht.1.trans ht.2⟩ ⟨hτ.1, hτ.2.trans ht.2⟩ hτ.1
    linarith
  linarith

/-- The Riccati upper bound `∂_t J ≤ (1/t + a) J` along a ray on which
`V ≤ 2a²`; no bound on the initial geodesic curvature is needed. -/
theorem almost_flat_riccati_upper {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {s t a : ℝ} (ha : 0 < a) (ht : 0 < t)
    (bound : ∀ τ ∈ Ioo 0 t, almostFlatPotential J (polarParameterCLM (τ, s)) ≤ 2 * a ^ 2) :
    radialPartial J (polarParameterCLM (t, s)) ≤ (1 / t + a) * J (polarParameterCLM (t, s)) := by
  set j : ℝ → ℝ := fun τ => J (polarParameterCLM (τ, s)) with hj
  set j₁ : ℝ → ℝ := fun τ => radialPartial J (polarParameterCLM (τ, s)) with hj₁
  set j₂ : ℝ → ℝ := fun τ => radialPartial (radialPartial J) (polarParameterCLM (τ, s))
    with hj₂
  have dj : ∀ τ, HasDerivAt j (j₁ τ) τ :=
    almost_flat_ray_hasDerivAt (smooth.differentiable (by simp)) s
  have dj₁ : ∀ τ, HasDerivAt j₁ (j₂ τ) τ :=
    almost_flat_ray_hasDerivAt ((radialPartial_smooth smooth).differentiable (by simp)) s
  have jacobi : ∀ τ ∈ Ioo 0 t, j₂ τ ≤ a ^ 2 * j τ := by
    intro τ hτ
    have e := almost_flat_potential_jacobi (smooth.of_le (by norm_num)) positive
      (polarParameterCLM (τ, s))
    have b := bound τ hτ
    have p := positive (polarParameterCLM (τ, s))
    simp only [hj, hj₂]
    nlinarith
  let h : ℝ → ℝ := fun τ => j₁ τ * Real.sinh (a * τ) - a * Real.cosh (a * τ) * j τ
  have dh : ∀ τ, HasDerivAt h ((j₂ τ - a ^ 2 * j τ) * Real.sinh (a * τ)) τ := by
    intro τ
    have dsinh : HasDerivAt (fun τ => Real.sinh (a * τ)) (Real.cosh (a * τ) * a) τ := by
      convert ((hasDerivAt_id' τ).const_mul a).sinh using 1
      ring
    have dcosh : HasDerivAt (fun τ => Real.cosh (a * τ)) (Real.sinh (a * τ) * a) τ := by
      convert ((hasDerivAt_id' τ).const_mul a).cosh using 1
      ring
    have d := ((dj₁ τ).fun_mul dsinh).fun_sub ((dcosh.const_mul a).fun_mul (dj τ))
    convert d using 1
    ring
  have continuousH : Continuous h := by
    have c1 : Continuous j₁ := continuous_iff_continuousAt.mpr fun τ => (dj₁ τ).continuousAt
    have c0 : Continuous j := continuous_iff_continuousAt.mpr fun τ => (dj τ).continuousAt
    exact (c1.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).sub
      ((continuous_const.mul (Real.continuous_cosh.comp
        (continuous_const.mul continuous_id))).mul c0)
  have anti : AntitoneOn h (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) continuousH.continuousOn
      (fun τ _ => (dh τ).differentiableAt.differentiableWithinAt)
    intro τ hτ
    rw [interior_Icc] at hτ
    rw [(dh τ).deriv]
    have sinhNonneg : 0 ≤ Real.sinh (a * τ) := Real.sinh_nonneg_iff.mpr (by nlinarith [hτ.1])
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [jacobi τ hτ]) sinhNonneg
  have hle : h t ≤ h 0 := anti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
  have h0 : h 0 = -a * j 0 := by simp [h]
  have j0 : 0 < j 0 := positive _
  have jt : 0 < j t := positive _
  have x0 : 0 < a * t := mul_pos ha ht
  have sinhPos : 0 < Real.sinh (a * t) := Real.sinh_pos_iff.mpr x0
  -- coth bound: `x cosh x ≤ (1 + x) sinh x`
  have coth : a * t * Real.cosh (a * t) ≤ (1 + a * t) * Real.sinh (a * t) := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    set x := a * t
    set E := Real.exp x with hE
    have Epos : 0 < E := Real.exp_pos x
    have square : 1 + 2 * x ≤ E * E := by
      rw [hE, ← Real.exp_add]
      linarith [Real.add_one_le_exp (x + x)]
    have key : (1 + x) * ((E - E⁻¹) / 2) - x * ((E + E⁻¹) / 2) =
        E⁻¹ * (E * E - 1 - 2 * x) / 2 := by
      field_simp
      ring
    have : 0 ≤ E⁻¹ * (E * E - 1 - 2 * x) / 2 :=
      div_nonneg (mul_nonneg (inv_pos.mpr Epos).le (by linarith)) (by norm_num)
    linarith
  have main : j₁ t * Real.sinh (a * t) ≤ a * Real.cosh (a * t) * j t := by
    have : h t ≤ -a * j 0 := hle.trans h0.le
    simp only [h] at this
    nlinarith
  -- divide by `sinh (a t) > 0`
  have goal : j₁ t * Real.sinh (a * t) ≤ (1 / t + a) * j t * Real.sinh (a * t) := by
    have step : a * Real.cosh (a * t) ≤ (1 / t + a) * Real.sinh (a * t) := by
      have e : (1 / t + a) * Real.sinh (a * t) = (1 + a * t) * Real.sinh (a * t) / t := by
        field_simp
      rw [e, le_div_iff₀ ht]
      nlinarith
    calc j₁ t * Real.sinh (a * t) ≤ a * Real.cosh (a * t) * j t := main
      _ ≤ (1 / t + a) * Real.sinh (a * t) * j t := mul_le_mul_of_nonneg_right step jt.le
      _ = (1 / t + a) * j t * Real.sinh (a * t) := by ring
  exact le_of_mul_le_mul_right goal sinhPos

/-- (II.1.26), the Riccati lower bound: `J ≤ (J(0)/∂_tJ(0) + t) ∂_t J` along a
ray on which `V ≥ 0`, when `∂_t J(0) > 0`. -/
theorem almost_flat_riccati_lower {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {s R : ℝ}
    (k0 : 0 < radialPartial J (polarParameterCLM (0, s)))
    (nonneg : ∀ τ ∈ Ioo 0 R, 0 ≤ almostFlatPotential J (polarParameterCLM (τ, s))) :
    ∀ t ∈ Icc 0 R, J (polarParameterCLM (t, s)) ≤
      (J (polarParameterCLM (0, s)) / radialPartial J (polarParameterCLM (0, s)) + t) *
        radialPartial J (polarParameterCLM (t, s)) := by
  set j : ℝ → ℝ := fun τ => J (polarParameterCLM (τ, s)) with hj
  set j₁ : ℝ → ℝ := fun τ => radialPartial J (polarParameterCLM (τ, s)) with hj₁
  set j₂ : ℝ → ℝ := fun τ => radialPartial (radialPartial J) (polarParameterCLM (τ, s))
    with hj₂
  have dj : ∀ τ, HasDerivAt j (j₁ τ) τ :=
    almost_flat_ray_hasDerivAt (smooth.differentiable (by simp)) s
  have dj₁ : ∀ τ, HasDerivAt j₁ (j₂ τ) τ :=
    almost_flat_ray_hasDerivAt ((radialPartial_smooth smooth).differentiable (by simp)) s
  set c := j 0 / j₁ 0 with hc
  have cpos : 0 < c := div_pos (positive _) k0
  let g : ℝ → ℝ := fun τ => (c + τ) * j₁ τ - j τ
  have dg : ∀ τ, HasDerivAt g ((c + τ) * j₂ τ) τ := by
    intro τ
    have d := (((hasDerivAt_id' τ).const_add c).fun_mul (dj₁ τ)).fun_sub (dj τ)
    convert d using 1
    ring
  have continuousG : Continuous g := continuous_iff_continuousAt.mpr fun τ => (dg τ).continuousAt
  have mono : MonotoneOn g (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R) continuousG.continuousOn
      (fun τ _ => (dg τ).differentiableAt.differentiableWithinAt)
    intro τ hτ
    rw [interior_Icc] at hτ
    rw [(dg τ).deriv]
    have e := almost_flat_potential_jacobi (smooth.of_le (by norm_num)) positive
      (polarParameterCLM (τ, s))
    have v := nonneg τ hτ
    have p := positive (polarParameterCLM (τ, s))
    have second : 0 ≤ j₂ τ := by
      simp only [hj₂]
      nlinarith
    exact mul_nonneg (by linarith [hτ.1]) second
  intro t ht
  have g0 : g 0 = 0 := by
    have hk : j₁ 0 ≠ 0 := k0.ne'
    simp only [g, add_zero, hc]
    rw [div_mul_cancel₀ (j 0) hk, sub_self]
  have := mono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rw [g0] at this
  simp only [g] at this
  change j t ≤ (c + t) * j₁ t
  linarith

/-- Convexity along a ray: `J(t) ≥ J(0) + t ∂_t J(0)` where `V ≥ 0`. -/
theorem almost_flat_ray_lower {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {s R : ℝ}
    (nonneg : ∀ τ ∈ Ioo 0 R, 0 ≤ almostFlatPotential J (polarParameterCLM (τ, s))) :
    ∀ t ∈ Icc 0 R, J (polarParameterCLM (0, s)) + t * radialPartial J (polarParameterCLM (0, s)) ≤
      J (polarParameterCLM (t, s)) ∧
      radialPartial J (polarParameterCLM (0, s)) ≤ radialPartial J (polarParameterCLM (t, s)) := by
  set j : ℝ → ℝ := fun τ => J (polarParameterCLM (τ, s)) with hj
  set j₁ : ℝ → ℝ := fun τ => radialPartial J (polarParameterCLM (τ, s)) with hj₁
  set j₂ : ℝ → ℝ := fun τ => radialPartial (radialPartial J) (polarParameterCLM (τ, s))
    with hj₂
  have dj : ∀ τ, HasDerivAt j (j₁ τ) τ :=
    almost_flat_ray_hasDerivAt (smooth.differentiable (by simp)) s
  have dj₁ : ∀ τ, HasDerivAt j₁ (j₂ τ) τ :=
    almost_flat_ray_hasDerivAt ((radialPartial_smooth smooth).differentiable (by simp)) s
  have continuous₁ : Continuous j₁ := continuous_iff_continuousAt.mpr fun τ => (dj₁ τ).continuousAt
  have mono₁ : MonotoneOn j₁ (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R) continuous₁.continuousOn
      (fun τ _ => (dj₁ τ).differentiableAt.differentiableWithinAt)
    intro τ hτ
    rw [interior_Icc] at hτ
    rw [(dj₁ τ).deriv]
    have e := almost_flat_potential_jacobi (smooth.of_le (by norm_num)) positive
      (polarParameterCLM (τ, s))
    have v := nonneg τ hτ
    have p := positive (polarParameterCLM (τ, s))
    simp only [hj₂]
    nlinarith
  let g : ℝ → ℝ := fun τ => j τ - j 0 - τ * j₁ 0
  have dg : ∀ τ, HasDerivAt g (j₁ τ - j₁ 0) τ := by
    intro τ
    have d := ((dj τ).sub_const (j 0)).fun_sub ((hasDerivAt_id' τ).mul_const (j₁ 0))
    convert d using 1
    ring
  have continuousG : Continuous g := continuous_iff_continuousAt.mpr fun τ => (dg τ).continuousAt
  have monoG : MonotoneOn g (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R) continuousG.continuousOn
      (fun τ _ => (dg τ).differentiableAt.differentiableWithinAt)
    intro τ hτ
    rw [interior_Icc] at hτ
    rw [(dg τ).deriv]
    have := mono₁ ⟨le_rfl, (hτ.1.trans hτ.2).le⟩ ⟨hτ.1.le, hτ.2.le⟩ hτ.1.le
    linarith
  intro t ht
  have zero : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, ht.1.trans ht.2⟩
  have first := monoG zero ht ht.1
  have g0 : g 0 = 0 := by simp [g]
  rw [g0] at first
  simp only [g] at first
  refine ⟨by change j 0 + t * j₁ 0 ≤ j t; linarith, mono₁ zero ht ht.1⟩

/-- Short times: `K̄(T) ≤ 2b² T ℓ(T)` when `0 ≤ V ≤ 2b²` on the box and `ℓ′(0) ≥ 0`. -/
theorem almost_flat_total_curvature_short {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {s₁ s₂ T b : ℝ} (hs : s₁ ≤ s₂) (hT : 0 ≤ T)
    (potential : ∀ z ∈ almostFlatBox 0 T s₁ s₂,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ 2 * b ^ 2)
    (convex : 0 ≤ almostFlatLevelCurvature J s₁ s₂ 0) :
    almostFlatTotalCurvature J 0 T s₁ s₂ ≤ 2 * b ^ 2 * T * almostFlatLevelLength J s₁ s₂ T := by
  have monoL := almost_flat_level_length_monotoneOn smooth positive hs
    (fun z hz => (potential z hz).1) convex
  unfold almostFlatTotalCurvature
  have level : ∀ t ∈ Ioo 0 T, (∫ s in s₁..s₂,
      almostFlatPotential J (polarParameterCLM (t, s)) * J (polarParameterCLM (t, s))) ≤
      2 * b ^ 2 * almostFlatLevelLength J s₁ s₂ T := by
    intro t ht
    have step : (∫ s in s₁..s₂,
        almostFlatPotential J (polarParameterCLM (t, s)) * J (polarParameterCLM (t, s))) ≤
        ∫ s in s₁..s₂, 2 * b ^ 2 * J (polarParameterCLM (t, s)) := by
      apply almost_flat_integral_mono_Ioo hs
      · exact ((almost_flat_potential_smooth smooth positive).continuous.mul
          smooth.continuous).comp (polarParameterCLM.continuous.comp
            (continuous_const.prodMk continuous_id)) |>.intervalIntegrable _ _
      · exact (continuous_const.mul (smooth.continuous.comp (polarParameterCLM.continuous.comp
            (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      · intro s hs'
        have v := potential _ (polarParameterCLM_mem_box ht hs')
        exact mul_le_mul_of_nonneg_right v.2 (positive _).le
    rw [intervalIntegral.integral_const_mul] at step
    have grow := monoL ⟨ht.1.le, ht.2.le⟩ ⟨hT, le_rfl⟩ ht.2.le
    have bsq : 0 ≤ 2 * b ^ 2 := by positivity
    exact step.trans (mul_le_mul_of_nonneg_left grow bsq)
  have bound := almost_flat_integral_mono_Ioo hT
    ((almost_flat_level_potential_continuous smooth positive s₁ s₂).intervalIntegrable _ _)
    intervalIntegrable_const level
  rw [intervalIntegral.integral_const] at bound
  simp only [sub_zero, smul_eq_mul] at bound
  linarith

/-- Short times: `ℓ(T) ≤ 2(ℓ(0) + T ℓ′(0))` when `0 ≤ V ≤ 2b²`, `bT ≤ 1`, `ℓ′(0) ≥ 0`. -/
theorem almost_flat_level_length_short {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {s₁ s₂ T b : ℝ} (hs : s₁ ≤ s₂) (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hbT : b * T ≤ 1)
    (potential : ∀ z ∈ almostFlatBox 0 T s₁ s₂,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ 2 * b ^ 2)
    (convex : 0 ≤ almostFlatLevelCurvature J s₁ s₂ 0) :
    almostFlatLevelLength J s₁ s₂ T ≤
      2 * (almostFlatLevelLength J s₁ s₂ 0 + T * almostFlatLevelCurvature J s₁ s₂ 0) := by
  have monoL := almost_flat_level_length_monotoneOn smooth positive hs
    (fun z hz => (potential z hz).1) convex
  have taylor := almost_flat_level_length_taylor smooth positive s₁ s₂ T
  have continuousK := (almost_flat_level_curvature_smooth smooth s₁ s₂).continuous
  have totalEq := almost_flat_total_curvature_eq smooth positive s₁ s₂
  have continuousTC : Continuous fun τ => almostFlatTotalCurvature J 0 τ s₁ s₂ := by
    simp_rw [totalEq]
    exact continuous_const.mul (continuousK.sub continuous_const)
  have level : ∀ τ ∈ Ioo 0 T, almostFlatTotalCurvature J 0 τ s₁ s₂ ≤
      (2 * b ^ 2 * almostFlatLevelLength J s₁ s₂ T) * τ := by
    intro τ hτ
    have short := almost_flat_total_curvature_short smooth positive hs hτ.1.le
      (fun z hz => potential z ⟨hz.1, hz.2.1.trans hτ.2, hz.2.2⟩) convex
    have grow := monoL ⟨hτ.1.le, hτ.2.le⟩ ⟨hT, le_rfl⟩ hτ.2.le
    have bsq : 0 ≤ 2 * b ^ 2 * τ := by have := hτ.1.le; positivity
    calc almostFlatTotalCurvature J 0 τ s₁ s₂ ≤ 2 * b ^ 2 * τ * almostFlatLevelLength J s₁ s₂ τ :=
          short
      _ ≤ 2 * b ^ 2 * τ * almostFlatLevelLength J s₁ s₂ T := mul_le_mul_of_nonneg_left grow bsq
      _ = _ := by ring
  have integral := almost_flat_integral_mono_Ioo
    (g := fun τ => (2 * b ^ 2 * almostFlatLevelLength J s₁ s₂ T) * τ) hT
    (continuousTC.intervalIntegrable _ _)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _) level
  rw [intervalIntegral.integral_const_mul, integral_id] at integral
  have L0 : 0 ≤ almostFlatLevelLength J s₁ s₂ T := almost_flat_level_length_nonneg positive hs T
  have bT2 : b ^ 2 * T ^ 2 ≤ 1 := by
    have : (b * T) ^ 2 ≤ 1 := by
      have := mul_nonneg hb hT
      nlinarith
    nlinarith
  have half : (1 / 2) * ((2 * b ^ 2 * almostFlatLevelLength J s₁ s₂ T) * ((T ^ 2 - 0 ^ 2) / 2)) ≤
      almostFlatLevelLength J s₁ s₂ T / 2 := by
    have : (1 / 2) * ((2 * b ^ 2 * almostFlatLevelLength J s₁ s₂ T) * ((T ^ 2 - 0 ^ 2) / 2)) =
        (b ^ 2 * T ^ 2) * almostFlatLevelLength J s₁ s₂ T / 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right bT2 L0
    linarith
  nlinarith

/-- The twofold integration by parts behind (II.1.16)–(II.1.17), for the
profile `ψ² = (1 - t/R)⁴`. -/
theorem almost_flat_parts_twice {ℓ k p : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (dℓ : ∀ t, HasDerivAt ℓ (k t) t) (dk : ∀ t, HasDerivAt k (p t) t) (cp : Continuous p) :
    ∫ t in (0:ℝ)..R, (1 - t / R) ^ 4 * p t =
      -k 0 - 4 * ℓ 0 / R + 12 / R ^ 2 * ∫ t in (0:ℝ)..R, (1 - t / R) ^ 2 * ℓ t := by
  have ck : Continuous k := continuous_iff_continuousAt.mpr fun t => (dk t).continuousAt
  have cℓ : Continuous ℓ := continuous_iff_continuousAt.mpr fun t => (dℓ t).continuousAt
  have du : ∀ t, HasDerivAt (fun t => (1 - t / R) ^ 4) (-(4 / R) * (1 - t / R) ^ 3) t := by
    intro t
    have d := (((hasDerivAt_id' t).div_const R).const_sub 1).fun_pow 4
    convert d using 1
    rw [show (4 : ℕ) - 1 = 3 from rfl]
    push_cast
    ring
  have dv : ∀ t, HasDerivAt (fun t => -(4 / R) * (1 - t / R) ^ 3)
      (12 / R ^ 2 * (1 - t / R) ^ 2) t := by
    intro t
    have d := ((((hasDerivAt_id' t).div_const R).const_sub 1).fun_pow 3).const_mul (-(4 / R))
    convert d using 1
    rw [show (3 : ℕ) - 1 = 2 from rfl]
    push_cast
    field_simp
    ring
  have first := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := R)
    (fun t _ => du t) (fun t _ => dk t)
    ((continuous_const.mul ((continuous_const.sub (continuous_id.div_const R)).pow 3)).intervalIntegrable _ _)
    (cp.intervalIntegrable _ _)
  have second := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := R)
    (fun t _ => dv t) (fun t _ => dℓ t)
    ((continuous_const.mul ((continuous_const.sub (continuous_id.div_const R)).pow 2)).intervalIntegrable _ _)
    (ck.intervalIntegrable _ _)
  rw [first, second]
  have one : (1 - R / R) = 0 := by field_simp; ring
  have pull : (∫ x in (0:ℝ)..R, 12 / R ^ 2 * (1 - x / R) ^ 2 * ℓ x) =
      12 / R ^ 2 * ∫ x in (0:ℝ)..R, (1 - x / R) ^ 2 * ℓ x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    ring
  rw [pull, one]
  simp only [zero_div, sub_zero]
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_potential_jacobi
#print axioms TwoAxisHelicoid.almost_flat_level_length_hasDerivAt
#print axioms TwoAxisHelicoid.almost_flat_level_curvature_hasDerivAt
#print axioms TwoAxisHelicoid.almost_flat_level_length_taylor
#print axioms TwoAxisHelicoid.almost_flat_level_curvature_monotoneOn
#print axioms TwoAxisHelicoid.almost_flat_level_length_lower
#print axioms TwoAxisHelicoid.almost_flat_riccati_upper
#print axioms TwoAxisHelicoid.almost_flat_riccati_lower
#print axioms TwoAxisHelicoid.almost_flat_ray_lower
#print axioms TwoAxisHelicoid.almost_flat_level_length_short
#print axioms TwoAxisHelicoid.almost_flat_parts_twice
