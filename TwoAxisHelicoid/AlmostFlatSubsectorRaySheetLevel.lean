import TwoAxisHelicoid.AlmostFlatSubsectorRaySheetOuter

/-!
# The ray-sheet lemma A8: level curves and the monotone angle

On the outer box `t₀ + 2c < t < t₁`, `s₀ < s < s₁`, with
`L = almostFlatRaySheetLog F β` (a continuous logarithm of `F`):

* `log ‖F‖ = re L` is strictly increasing along every ray
  (`AlmostFlatRaySheetData.radial_strictMonoOn`);
* for `4c < r < (1 - η)(t₁ - t₀) - c` every ray meets the level `‖F‖ = r` exactly
  once (`level_exists`, `level_unique`);
* the chart `Λ = (re L, s)` is injective with invertible derivative, so by the
  inverse function theorem the level curve `s ↦ (τ_r(s), s)` is differentiable
  (`level_curve_hasDerivAt`);
* along the level curve the angle `im L` has derivative `det DL / ∂_t re L > 0`,
  hence it is strictly increasing (`level_curve`).

This is the monotone (Λ-rectangle) route of blueprint §3 A8; no covering-space
argument and no injectivity of `F` itself is used.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped ContDiff Topology

/-- The chart `Λ = (re L, s)` of the outer box. -/
def almostFlatRaySheetChart (F : ℂ → ℂ) (β : ℝ → ℝ) (z : ℂ) : ℂ :=
  polarParameterCLM ((almostFlatRaySheetLog F β z).re, z.im)

/-- An injective real-linear endomorphism of `ℂ` as a continuous linear equivalence. -/
def almostFlatRaySheetEquiv (D : ℂ →L[ℝ] ℂ) (injective : Function.Injective D) :
    ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveEndo D.toLinearMap injective).toContinuousLinearEquiv

theorem almost_flat_ray_sheet_equiv_coe (D : ℂ →L[ℝ] ℂ) (injective : Function.Injective D) :
    ((almostFlatRaySheetEquiv D injective : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) = D :=
  ContinuousLinearMap.ext fun _ => rfl

/-- The lateral parameter line `σ ↦ t + σ i` has derivative `i`. -/
theorem almost_flat_ray_sheet_lateral_hasDerivAt (t σ : ℝ) :
    HasDerivAt (fun σ : ℝ => polarParameterCLM (t, σ)) I σ := by
  have h : HasDerivAt (fun σ : ℝ => (t : ℂ) + (σ : ℂ) * I) I σ := by
    simpa using (((hasDerivAt_id σ).ofReal_comp).mul_const I).const_add (t : ℂ)
  convert h using 1
  funext σ
  simp

theorem almost_flat_ray_sheet_re_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (h : HasDerivAt g g' t) : HasDerivAt (fun t => (g t).re) g'.re t :=
  reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem almost_flat_ray_sheet_im_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (h : HasDerivAt g g' t) : HasDerivAt (fun t => (g t).im) g'.im t :=
  imCLM.hasFDerivAt.comp_hasDerivAt t h

namespace AlmostFlatRaySheetData

variable {F : ℂ → ℂ} {W : Set ℂ} {β : ℝ → ℝ} {t₀ t₁ s₀ s₁ η c : ℝ}

/-- A level radius in the window forces the outer box to be nonempty. -/
theorem window (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {r : ℝ}
    (hr : 4 * c < r) (hr' : r < (1 - η) * (t₁ - t₀) - c) : t₀ + 2 * c < t₁ := by
  by_contra hcon
  push Not at hcon
  have hc := data.c_nonneg
  have hη := data.small
  rcases le_or_gt t₀ t₁ with hle | hlt
  · have hη0 := data.eta_nonneg hle
    have product : 0 ≤ η * (t₁ - t₀) := mul_nonneg hη0 (by linarith)
    have expand : (1 - η) * (t₁ - t₀) = (t₁ - t₀) - η * (t₁ - t₀) := by ring
    linarith
  · have negative : (1 - η) * (t₁ - t₀) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

/-- `re L = log ‖F‖` is strictly increasing along each ray of the outer box. -/
theorem radial_strictMonoOn (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {s : ℝ}
    (hs : s ∈ Ioo s₀ s₁) :
    StrictMonoOn (fun t => (almostFlatRaySheetLog F β (polarParameterCLM (t, s))).re)
      (Ioo (t₀ + 2 * c) t₁) := by
  have derivative : ∀ t ∈ Ioo (t₀ + 2 * c) t₁,
      HasDerivAt (fun t => (almostFlatRaySheetLog F β (polarParameterCLM (t, s))).re)
        (fderiv ℝ (almostFlatRaySheetLog F β) (polarParameterCLM (t, s)) 1).re t := by
    intro t ht
    have hz := polarParameterCLM_mem_box ht hs
    have hL : HasFDerivAt (almostFlatRaySheetLog F β)
        (fderiv ℝ (almostFlatRaySheetLog F β) (polarParameterCLM (t, s)))
        (polarParameterCLM (t, s)) :=
      ((data.contDiffAt_log hz).differentiableAt (by simp)).hasFDerivAt
    have inner : HasDerivAt
        (almostFlatRaySheetLog F β ∘ fun τ : ℝ => polarParameterCLM (τ, s))
        (fderiv ℝ (almostFlatRaySheetLog F β) (polarParameterCLM (t, s)) 1) t :=
      hL.comp_hasDerivAt t (almost_flat_ray_param_hasDerivAt s t)
    exact almost_flat_ray_sheet_re_hasDerivAt inner
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun t ht => (derivative t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    rw [(derivative t ht).deriv]
    exact data.log_radial_pos (polarParameterCLM_mem_box ht hs)

/-- Every ray meets each level `‖F‖ = r` of the window. -/
theorem level_exists (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {r s : ℝ}
    (hs : s ∈ Ioo s₀ s₁) (hr : 4 * c < r) (hr' : r < (1 - η) * (t₁ - t₀) - c) :
    ∃ t ∈ Ioo (t₀ + 2 * c) t₁, ‖F (polarParameterCLM (t, s))‖ = r := by
  have hc := data.c_nonneg
  have open' := data.window hr hr'
  have hη0 := data.eta_nonneg (by linarith)
  have hη := data.small
  have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
  have unit := Complex.norm_exp_ofReal_mul_I (β s)
  have continuous : ContinuousOn (fun t => ‖F (polarParameterCLM (t, s))‖)
      (Icc (t₀ + 2 * c) t₁) := by
    intro t ht
    have hW := data.closed t ⟨by linarith [ht.1], ht.2⟩ s hsI
    have line : ContinuousAt (fun t : ℝ => polarParameterCLM (t, s)) t :=
      (polarParameterCLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact (ContinuousAt.comp (g := F) (f := fun t : ℝ => polarParameterCLM (t, s)) (x := t)
      (data.contDiffAt hW).continuousAt line).norm.continuousWithinAt
  have low : ‖F (polarParameterCLM (t₀ + 2 * c, s))‖ < r := by
    have position := data.position ⟨by linarith, open'.le⟩ hsI
    obtain ⟨-, -, -, -, upper⟩ := almost_flat_ray_sheet_twist_bounds
      (F := F (polarParameterCLM (t₀ + 2 * c, s))) unit (by linarith : (0 : ℝ) ≤ t₀ + 2 * c - t₀)
    have product : η * (t₀ + 2 * c - t₀) ≤ 1 / 10 * (t₀ + 2 * c - t₀) :=
      mul_le_mul_of_nonneg_right hη (by linarith)
    linarith
  have high : r < ‖F (polarParameterCLM (t₁, s))‖ := by
    have position := data.position ⟨by linarith, le_rfl⟩ hsI
    obtain ⟨-, -, -, lower, -⟩ := almost_flat_ray_sheet_twist_bounds
      (F := F (polarParameterCLM (t₁, s))) unit (by linarith : (0 : ℝ) ≤ t₁ - t₀)
    have expand : (1 - η) * (t₁ - t₀) = (t₁ - t₀) - η * (t₁ - t₀) := by ring
    linarith
  obtain ⟨t, ht, value⟩ := intermediate_value_Ioo open'.le continuous ⟨low, high⟩
  exact ⟨t, ht, value⟩

/-- Each ray meets each level at most once. -/
theorem level_unique (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {s t t' : ℝ}
    (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo (t₀ + 2 * c) t₁) (ht' : t' ∈ Ioo (t₀ + 2 * c) t₁)
    (same : ‖F (polarParameterCLM (t, s))‖ = ‖F (polarParameterCLM (t', s))‖) : t = t' := by
  apply (data.radial_strictMonoOn hs).injOn ht ht'
  simp only [almost_flat_ray_sheet_log_re]
  rw [same]

/-- The chart `Λ = (re L, s)` is injective on the outer box. -/
theorem chart_injOn (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) :
    InjOn (almostFlatRaySheetChart F β) (almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁) := by
  intro z hz z' hz' same
  have hre := congrArg Complex.re same
  have him := congrArg Complex.im same
  simp only [almostFlatRaySheetChart, polarParameterCLM_re, polarParameterCLM_im] at hre him
  have hs : z.im ∈ Ioo s₀ s₁ := ⟨hz.2.2.1, hz.2.2.2⟩
  have reEqual : z.re = z'.re := by
    apply (data.radial_strictMonoOn hs).injOn ⟨hz.1, hz.2.1⟩ ⟨hz'.1, hz'.2.1⟩
    simp only [almost_flat_ray_sheet_point]
    rw [hre, him, almost_flat_ray_sheet_point]
  exact Complex.ext reEqual him

/-- **The level curve is differentiable, and the angle increases along it.** -/
theorem level_curve_hasDerivAt (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c)
    {r : ℝ} {h : ℝ → ℂ}
    (mem : ∀ s ∈ Ioo s₀ s₁, h s ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁ ∧ ‖F (h s)‖ = r ∧
      (h s).im = s)
    {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    ∃ v : ℂ, HasDerivAt h v s ∧ 0 < (fderiv ℝ (almostFlatRaySheetLog F β) (h s) v).im := by
  obtain ⟨hz, hnorm, him⟩ := mem s hs
  set z := h s
  have smoothL := data.contDiffAt_log hz
  have derivL := (smoothL.differentiableAt (by simp)).hasFDerivAt
  let D : ℂ →L[ℝ] ℂ := polarParameterCLM.comp ((reCLM.comp (fderiv ℝ (almostFlatRaySheetLog F β) z)).prod imCLM)
  have applyD : ∀ v, D v = polarParameterCLM ((fderiv ℝ (almostFlatRaySheetLog F β) z v).re, v.im) := fun _ => rfl
  have smoothChart : ContDiffAt ℝ ∞ (almostFlatRaySheetChart F β) z :=
    polarParameterCLM.contDiff.contDiffAt.comp z
      ((reCLM.contDiff.contDiffAt.comp z smoothL).prodMk imCLM.contDiff.contDiffAt)
  have derivChart : HasFDerivAt (almostFlatRaySheetChart F β) D z :=
    polarParameterCLM.hasFDerivAt.comp z ((reCLM.hasFDerivAt.comp z derivL).prodMk
      imCLM.hasFDerivAt)
  have radial := data.log_radial_pos hz
  have orient := data.log_orientation hz
  have expansion : ∀ v, fderiv ℝ (almostFlatRaySheetLog F β) z v = v.re • fderiv ℝ (almostFlatRaySheetLog F β) z 1 + v.im • fderiv ℝ (almostFlatRaySheetLog F β) z I :=
    fun v => real_linear_complex_expansion (fderiv ℝ (almostFlatRaySheetLog F β) z) v
  have injectiveD : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v zero
    rw [applyD] at zero
    have hre := congrArg Complex.re zero
    have hiv := congrArg Complex.im zero
    simp only [polarParameterCLM_re, polarParameterCLM_im, zero_re, zero_im] at hre hiv
    rw [expansion v, hiv, zero_smul, add_zero, Complex.smul_re, smul_eq_mul] at hre
    have hvre : v.re = 0 := by
      rcases mul_eq_zero.mp hre with h0 | h0
      · exact h0
      · exact absurd h0 radial.ne'
    exact Complex.ext hvre hiv
  let A := almostFlatRaySheetEquiv D injectiveD
  have coeA : (A : ℂ →L[ℝ] ℂ) = D := almost_flat_ray_sheet_equiv_coe D injectiveD
  have strict : HasStrictFDerivAt (almostFlatRaySheetChart F β) (A : ℂ →L[ℝ] ℂ) z :=
    smoothChart.hasStrictFDerivAt' (by rw [coeA]; exact derivChart) (by simp)
  let ψ := strict.localInverse (almostFlatRaySheetChart F β) A z
  let y : ℝ → ℂ := fun σ => polarParameterCLM (Real.log r, σ)
  have chartValue : almostFlatRaySheetChart F β z = y s := by
    simp only [almostFlatRaySheetChart, y, almost_flat_ray_sheet_log_re, hnorm, him]
  have yderiv : HasDerivAt y I s := almost_flat_ray_sheet_lateral_hasDerivAt (Real.log r) s
  have ytends : Tendsto y (𝓝 s) (𝓝 (almostFlatRaySheetChart F β z)) := by
    rw [chartValue]
    exact yderiv.continuousAt.tendsto
  have inside : ∀ᶠ w in 𝓝 (almostFlatRaySheetChart F β z),
      ψ w ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁ := by
    have tends := strict.localInverse_continuousAt.tendsto
    rw [strict.localInverse_apply_image] at tends
    exact tends.eventually ((isOpen_almostFlatBox _ _ _ _).mem_nhds hz)
  have locallyEqual : h =ᶠ[𝓝 s] ψ ∘ y := by
    filter_upwards [ytends.eventually inside, ytends.eventually strict.eventually_right_inverse,
      (isOpen_Ioo (a := s₀) (b := s₁)).mem_nhds hs] with σ hin hright hσ
    obtain ⟨hzσ, hnormσ, himσ⟩ := mem σ hσ
    apply data.chart_injOn hzσ hin
    show almostFlatRaySheetChart F β (h σ) = almostFlatRaySheetChart F β (ψ (y σ))
    rw [hright]
    simp only [almostFlatRaySheetChart, y, almost_flat_ray_sheet_log_re, hnormσ, himσ]
  have ψderiv : HasFDerivAt ψ ((A.symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (y s) := by
    rw [← chartValue]
    exact strict.to_localInverse.hasFDerivAt
  have hderiv : HasDerivAt h (A.symm I) s :=
    (ψderiv.comp_hasDerivAt s yderiv).congr_of_eventuallyEq locallyEqual
  refine ⟨A.symm I, hderiv, ?_⟩
  set v := A.symm I
  have Av : D v = I := by
    rw [← coeA]
    exact A.apply_symm_apply I
  rw [applyD] at Av
  have hre := congrArg Complex.re Av
  have hiv := congrArg Complex.im Av
  simp only [polarParameterCLM_re, polarParameterCLM_im, I_re, I_im] at hre hiv
  rw [expansion v, hiv, one_smul] at hre ⊢
  simp only [add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hre ⊢
  have conjIm : (starRingEnd ℂ (fderiv ℝ (almostFlatRaySheetLog F β) z 1) * fderiv ℝ (almostFlatRaySheetLog F β) z I).im =
      (fderiv ℝ (almostFlatRaySheetLog F β) z 1).re * (fderiv ℝ (almostFlatRaySheetLog F β) z I).im - (fderiv ℝ (almostFlatRaySheetLog F β) z 1).im * (fderiv ℝ (almostFlatRaySheetLog F β) z I).re := by
    simp only [mul_im, conj_re, conj_im]
    ring
  rw [conjIm] at orient
  have key : (v.re * (fderiv ℝ (almostFlatRaySheetLog F β) z 1).im + (fderiv ℝ (almostFlatRaySheetLog F β) z I).im) * (fderiv ℝ (almostFlatRaySheetLog F β) z 1).re =
      (fderiv ℝ (almostFlatRaySheetLog F β) z 1).re * (fderiv ℝ (almostFlatRaySheetLog F β) z I).im - (fderiv ℝ (almostFlatRaySheetLog F β) z 1).im * (fderiv ℝ (almostFlatRaySheetLog F β) z I).re := by
    linear_combination (fderiv ℝ (almostFlatRaySheetLog F β) z 1).im * hre
  rw [← key] at orient
  exact pos_of_mul_pos_left orient radial.le

/-- **Level curves.** For `4c < r < (1 - η)(t₁ - t₀) - c` the level `‖F‖ = r` of the
outer box is a graph `s ↦ h s` over `(s₀, s₁)`, and the angle `im L` is continuous and
strictly increasing along it. -/
theorem level_curve (data : AlmostFlatRaySheetData F W β t₀ t₁ s₀ s₁ η c) {r : ℝ}
    (hr : 4 * c < r) (hr' : r < (1 - η) * (t₁ - t₀) - c) :
    ∃ h : ℝ → ℂ,
      (∀ s ∈ Ioo s₀ s₁, h s ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁ ∧ ‖F (h s)‖ = r ∧
        (h s).im = s) ∧
      (∀ z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁, ‖F z‖ = r → h z.im = z) ∧
      ContinuousOn (fun s => (almostFlatRaySheetLog F β (h s)).im) (Ioo s₀ s₁) ∧
      StrictMonoOn (fun s => (almostFlatRaySheetLog F β (h s)).im) (Ioo s₀ s₁) := by
  have chooser : ∀ s, ∃ t, s ∈ Ioo s₀ s₁ →
      t ∈ Ioo (t₀ + 2 * c) t₁ ∧ ‖F (polarParameterCLM (t, s))‖ = r := by
    intro s
    by_cases hs : s ∈ Ioo s₀ s₁
    · obtain ⟨t, ht, value⟩ := data.level_exists hs hr hr'
      exact ⟨t, fun _ => ⟨ht, value⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose τ hτ using chooser
  let h : ℝ → ℂ := fun s => polarParameterCLM (τ s, s)
  have mem : ∀ s ∈ Ioo s₀ s₁, h s ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁ ∧ ‖F (h s)‖ = r ∧
      (h s).im = s := fun s hs =>
    ⟨polarParameterCLM_mem_box (hτ s hs).1 hs, (hτ s hs).2, polarParameterCLM_im _ _⟩
  have unique : ∀ z ∈ almostFlatBox (t₀ + 2 * c) t₁ s₀ s₁, ‖F z‖ = r → h z.im = z := by
    intro z hz value
    have hs : z.im ∈ Ioo s₀ s₁ := ⟨hz.2.2.1, hz.2.2.2⟩
    have same : τ z.im = z.re := data.level_unique hs (hτ z.im hs).1 ⟨hz.1, hz.2.1⟩ (by
      rw [(hτ z.im hs).2, almost_flat_ray_sheet_point, value])
    simp only [h, same, almost_flat_ray_sheet_point]
  have derivative : ∀ s ∈ Ioo s₀ s₁, ∃ v : ℝ,
      HasDerivAt (fun s => (almostFlatRaySheetLog F β (h s)).im) v s ∧ 0 < v := by
    intro s hs
    obtain ⟨v, hv, positive⟩ := data.level_curve_hasDerivAt mem hs
    have smoothL := data.contDiffAt_log (mem s hs).1
    have hL : HasFDerivAt (almostFlatRaySheetLog F β)
        (fderiv ℝ (almostFlatRaySheetLog F β) (h s)) (h s) :=
      (smoothL.differentiableAt (by simp)).hasFDerivAt
    have inner : HasDerivAt (fun s => almostFlatRaySheetLog F β (h s))
        (fderiv ℝ (almostFlatRaySheetLog F β) (h s) v) s :=
      hL.comp_hasDerivAt s hv
    exact ⟨_, almost_flat_ray_sheet_im_hasDerivAt inner, positive⟩
  have continuous : ContinuousOn (fun s => (almostFlatRaySheetLog F β (h s)).im) (Ioo s₀ s₁) :=
    fun s hs => (derivative s hs).choose_spec.1.continuousAt.continuousWithinAt
  refine ⟨h, mem, unique, continuous, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) continuous
  intro s hs
  rw [interior_Ioo] at hs
  obtain ⟨v, hv, positive⟩ := derivative s hs
  rw [hv.deriv]
  exact positive

end AlmostFlatRaySheetData

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.window
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.radial_strictMonoOn
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.level_exists
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.level_unique
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.chart_injOn
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.level_curve_hasDerivAt
#print axioms TwoAxisHelicoid.AlmostFlatRaySheetData.level_curve
