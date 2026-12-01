import TwoAxisHelicoid.TubeOssermanVSlitExchange
import TwoAxisHelicoid.TubeMorreyLipschitz
import TwoAxisHelicoid.TubeTIMorreyImmersed

/-!
# Osserman glue: closing `IsTubeRegionBarrier.OssermanGlue`

This module closes hypothesis (i) of `TwoAxisHelicoid/TubeTIMorreyImmersed.lean`, proving
`IsTubeRegionBarrier.ossermanGlue : h.OssermanGlue γU` for every tube region barrier `h` and
free loop `γU`.

Pipeline:
1. `osserman_glue_foldModel_mono`: `FoldModel` passes to every smaller positive radius.
2. `osserman_glue_transverse_conormal_lt`: two injective linear maps `A, B : ℂ →L[ℝ] 𝔼` with
   `A 1 = B 1` and distinct ranges have strictly non-parallel conormals
   `⟪npos, nneg⟫ < ‖npos‖ * ‖nneg‖`.
3. `osserman_glue_immersion_bound`: a `C²` map `S : ℂ → 𝔼` with injective derivative at `0`
   satisfies a uniform lower bound `‖w‖ ≤ Λ * ‖fderiv ℝ S z w‖` on a neighborhood of `0`.
4. `osserman_glue_foldModel`: from `SmoothDiskExtension q Q` and `OssermanArcDatum` at a crease
   point `s₀ ∈ Ioo 0 t₁` with `γ s₀, γ' s₀ ∈ ball 0 1`, builds `FoldModel Spos Sneg r_m θ₀ Λ` for
   `Spos z = (Q (τ₁ (s₀ + z)) : 𝔼)` and `Sneg z = (Q (τ₂ (s₀ + z)) : 𝔼)`.
5. `IsTubeRegionBarrier.ossermanGlue`: shortens the tame double-point arc inside `closedBall 0 1`
   (`tube_arc_tame_restrict`), builds the non-degenerate equal-area V-slit exchange competitor
   (`tube_vslit_exchange_competitor`), shrinks the chart radius to fit inside the `FoldModel` ball
   (`vslit_chart_shrink`), and derives `False` from `tube_morrey_lip_fold_contradiction`
   (`TwoAxisHelicoid/TubeMorreyLipschitz.lean` / `TwoAxisHelicoid/TubeFoldRounding.lean`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Real Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### Monotonicity and linear algebra for `FoldModel` -/

section FoldModelHelpers

/-- `FoldModel` passes to every smaller positive radius. -/
theorem osserman_glue_foldModel_mono {Spos Sneg : ℂ → 𝔼} {r₁ r₂ θ₀ Λ : ℝ}
    (model : FoldModel Spos Sneg r₁ θ₀ Λ) (hr₂ : 0 < r₂) (hle : r₂ ≤ r₁) :
    FoldModel Spos Sneg r₂ θ₀ Λ where
  positiveρ₀ := hr₂
  positiveθ₀ := model.positiveθ₀
  rightAngle := model.rightAngle
  positiveΛ := model.positiveΛ
  smoothpos := model.smoothpos.mono (ball_subset_ball hle)
  smoothneg := model.smoothneg.mono (ball_subset_ball hle)
  secondpos := fun z hz => model.secondpos z (ball_subset_ball hle hz)
  secondneg := fun z hz => model.secondneg z (ball_subset_ball hle hz)
  immersionpos := fun z hz => model.immersionpos z (ball_subset_ball hle hz)
  immersionneg := fun z hz => model.immersionneg z (ball_subset_ball hle hz)
  crease := fun x hx => model.crease x (lt_of_lt_of_le hx hle)
  folded := fun x hx => model.folded x (lt_of_lt_of_le hx hle)

/-- Two injective real-linear maps `A, B : ℂ →L[ℝ] 𝔼` agreeing on `1` with distinct ranges have
strictly non-parallel conormals `⟪npos, nneg⟫ < ‖npos‖ * ‖nneg‖`. -/
theorem osserman_glue_transverse_conormal_lt {A B : ℂ →L[ℝ] 𝔼}
    (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hcrease : A 1 = B 1)
    (hrange : LinearMap.range A.toLinearMap ≠ LinearMap.range B.toLinearMap) :
    let T := A 1
    let npos := A I - (⟪A I, T⟫ / ‖T‖ ^ 2) • T
    let nneg := B I - (⟪B I, T⟫ / ‖T‖ ^ 2) • T
    0 < ‖npos‖ ∧ 0 < ‖nneg‖ ∧ ⟪npos, nneg⟫ < ‖npos‖ * ‖nneg‖ := by
  intro T npos nneg
  set cp : ℝ := ⟪A I, T⟫ / ‖T‖ ^ 2
  set cm : ℝ := ⟪B I, T⟫ / ‖T‖ ^ 2
  have hnpos_ne : npos ≠ 0 := by
    intro h0
    have h1 : A I = cp • A 1 := sub_eq_zero.mp h0
    have h2 : A I = A (cp • (1 : ℂ)) := by rw [map_smul]; exact h1
    have h3 : I = cp • (1 : ℂ) := hAinj h2
    have h4 := congrArg Complex.im h3
    simp [Complex.real_smul] at h4
  have hnneg_ne : nneg ≠ 0 := by
    intro h0
    have h1 : B I = cm • B 1 := by
      have hsub : B I = cm • T := sub_eq_zero.mp h0
      rwa [show T = B 1 from hcrease] at hsub
    have h2 : B I = B (cm • (1 : ℂ)) := by rw [map_smul]; exact h1
    have h3 : I = cm • (1 : ℂ) := hBinj h2
    have h4 := congrArg Complex.im h3
    simp [Complex.real_smul] at h4
  have hnpos_pos : 0 < ‖npos‖ := norm_pos_iff.mpr hnpos_ne
  have hnneg_pos : 0 < ‖nneg‖ := norm_pos_iff.mpr hnneg_ne
  refine ⟨hnpos_pos, hnneg_pos, lt_of_le_of_ne (real_inner_le_norm npos nneg) ?_⟩
  intro heq
  -- Equality in Cauchy-Schwarz forces `‖nneg‖ • npos = ‖npos‖ • nneg`
  have hdiff_sq : ‖‖nneg‖ • npos - ‖npos‖ • nneg‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hnneg_pos.le,
      Real.norm_of_nonneg hnpos_pos.le, real_inner_smul_left, real_inner_smul_right, heq]
    ring
  have hdiff0 : ‖nneg‖ • npos = ‖npos‖ • nneg :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  set k : ℝ := ‖nneg‖ / ‖npos‖ with hk
  have hkpos : 0 < k := div_pos hnneg_pos hnpos_pos
  have hnneg_eq : nneg = k • npos := by
    rw [hk, div_eq_inv_mul, mul_smul, hdiff0, smul_smul, inv_mul_cancel₀ hnpos_pos.ne', one_smul]
  have hnpos_eq : npos = k⁻¹ • nneg := by
    rw [hnneg_eq, smul_smul, inv_mul_cancel₀ hkpos.ne', one_smul]
  -- Deduce `LinearMap.range A.toLinearMap = LinearMap.range B.toLinearMap`
  apply hrange
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  have hBI : B I = A ((cm - k * cp) • (1 : ℂ) + k • I) := by
    rw [map_add, map_smul, map_smul]
    have h1 : B I = nneg + cm • T := (sub_add_cancel (B I) (cm • T)).symm
    have h2 : npos = A I - cp • A 1 := rfl
    rw [h1, hnneg_eq, h2, show T = A 1 from rfl, smul_sub, smul_smul, sub_smul]
    abel
  have hAI : A I = B ((cp - k⁻¹ * cm) • (1 : ℂ) + k⁻¹ • I) := by
    rw [map_add, map_smul, map_smul]
    have h1 : A I = npos + cp • T := (sub_add_cancel (A I) (cp • T)).symm
    have h2 : nneg = B I - cm • B 1 := by
      have : B I - cm • T = B I - cm • B 1 := by rw [show T = B 1 from hcrease]
      exact this
    rw [h1, hnpos_eq, h2, show T = B 1 from hcrease, smul_sub, smul_smul, sub_smul]
    abel
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(v.re + v.im * (cp - k⁻¹ * cm)) • (1 : ℂ) + (v.im * k⁻¹) • I, ?_⟩
    have hv : v = v.re • (1 : ℂ) + v.im • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one]; exact (Complex.re_add_im v).symm
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hcrease, hAI,
      map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, add_smul]
    abel
  · rintro ⟨v, rfl⟩
    refine ⟨(v.re + v.im * (cm - k * cp)) • (1 : ℂ) + (v.im * k) • I, ?_⟩
    have hv : v = v.re • (1 : ℂ) + v.im • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one]; exact (Complex.re_add_im v).symm
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hcrease, hBI,
      map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, add_smul]
    abel

/-- Uniform local immersion bound for a `C²` map `S : ℂ → 𝔼` with injective derivative at `0`. -/
theorem osserman_glue_immersion_bound {S : ℂ → 𝔼}
    (hS : ContDiffAt ℝ 2 S 0) (hinj : Function.Injective (fderiv ℝ S 0)) :
    ∃ r > 0, ∃ Λ > 0, ∀ z ∈ ball (0 : ℂ) r, ∀ w : ℂ, ‖w‖ ≤ Λ * ‖fderiv ℝ S z w‖ := by
  set A : ℂ →L[ℝ] 𝔼 := fderiv ℝ S 0 with hA
  have hcomp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hcont : ContinuousOn (fun w : ℂ => ‖A w‖) (sphere 0 1) :=
    (continuous_norm.comp A.continuous).continuousOn
  obtain ⟨w₀, hw₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀
  have hw₀_ne : w₀ ≠ 0 := by intro h; rw [h, norm_zero] at hw₀_norm; exact zero_ne_one hw₀_norm
  have hc₀ : 0 < ‖A w₀‖ := norm_pos_iff.mpr fun h => hw₀_ne (hinj (h.trans (map_zero A).symm))
  have hlower0 : ∀ w : ℂ, ‖A w₀‖ * ‖w‖ ≤ ‖A w‖ := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
      set u : ℂ := ‖w‖⁻¹ • w
      have hu : u ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le),
          inv_mul_cancel₀ hnw.ne']
      have h1 : ‖A w₀‖ ≤ ‖A u‖ := hmin hu
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hnw.le
      rw [mul_right_comm, inv_mul_cancel₀ hnw.ne', one_mul] at h2
      exact h2
  have hfdCont : ContinuousAt (fderiv ℝ S) 0 :=
    (hS.fderiv_right (m := 1) (by norm_num)).continuousAt
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hfdCont (‖A w₀‖ / 2) (half_pos hc₀)
  refine ⟨r, hr, 2 / ‖A w₀‖, div_pos (by norm_num) hc₀, fun z hz w => ?_⟩
  have hdist : ‖fderiv ℝ S z - A‖ < ‖A w₀‖ / 2 := by
    have := hclose (by simpa [mem_ball] using hz)
    rwa [dist_eq_norm] at this
  have hpert : ‖(fderiv ℝ S z - A) w‖ ≤ ‖A w₀‖ / 2 * ‖w‖ :=
    ((fderiv ℝ S z - A).le_opNorm w).trans (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg w))
  have htri : ‖A w‖ - ‖(fderiv ℝ S z - A) w‖ ≤ ‖fderiv ℝ S z w‖ := by
    have h1 := norm_sub_norm_le (A w) ((A - fderiv ℝ S z) w)
    have h2 : A w - (A - fderiv ℝ S z) w = fderiv ℝ S z w := by
      rw [sub_apply]; abel
    have h3 : (A - fderiv ℝ S z) w = -((fderiv ℝ S z - A) w) := by
      simp only [sub_apply]; abel
    rw [h2, h3, norm_neg] at h1
    exact h1
  have hlow : ‖A w₀‖ / 2 * ‖w‖ ≤ ‖fderiv ℝ S z w‖ := by linarith [hlower0 w]
  have hmul := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 2 / ‖A w₀‖ by positivity)
  have hcancel : 2 / ‖A w₀‖ * (‖A w₀‖ / 2 * ‖w‖) = ‖w‖ := by
    rw [← mul_assoc, div_mul_div_cancel₀ hc₀.ne', div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  linarith

/-- Build `FoldModel` for `Spos z = (Q (τ₁ (s₀ + z)) : 𝔼)` and `Sneg z = (Q (τ₂ (s₀ + z)) : 𝔼)`
from `SmoothDiskExtension q Q` and `OssermanArcDatum`. -/
theorem osserman_glue_foldModel {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) {q : C(closedDisk, h.positive)} {Q : ℂ → h.positive}
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    {z₀ : ℂ} {t₁ : ℝ} {γ γ' : ℝ → ℂ} {τ₁ τ₂ : ℂ → ℂ}
    (datum : OssermanArcDatum (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) z₀ t₁ γ γ' τ₁ τ₂)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 t₁) (hγin : γ s₀ ∈ ball (0 : ℂ) 1) (hγ'in : γ' s₀ ∈ ball (0 : ℂ) 1) :
    let Q_E : ℂ → 𝔼 := fun w => (Q w : 𝔼)
    let Spos : ℂ → 𝔼 := fun z => Q_E (τ₁ ((s₀ : ℂ) + z))
    let Sneg : ℂ → 𝔼 := fun z => Q_E (τ₂ ((s₀ : ℂ) + z))
    ∃ (r_m θ₀ Λ : ℝ),
      FoldModel Spos Sneg r_m θ₀ Λ ∧
      ∀ z ∈ ball (0 : ℂ) r_m, τ₁ ((s₀ : ℂ) + z) ∈ closedBall (0 : ℂ) 1 ∧
        τ₂ ((s₀ : ℂ) + z) ∈ closedBall (0 : ℂ) 1 := by
  intro Q_E Spos Sneg
  obtain ⟨_, N, hNopen, hDN, hQsmooth⟩ := hQ
  have hQE_smooth : ContDiffOn ℝ ∞ Q_E N := by
    have hmd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, 𝔼) ∞ Q_E N :=
      (DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff h.positive Q N).mpr hQsmooth
    exact contMDiffOn_iff_contDiffOn.mp hmd
  -- Smoothness of `Spos` and `Sneg` on a small open ball `ball 0 r₁`
  have hs₀_re : ((s₀ : ℂ)).re = s₀ := Complex.ofReal_re s₀
  have hτ_sm0 := datum.chart_smooth (s₀ : ℂ) (by rw [hs₀_re]; exact hs₀.1)
    (by rw [hs₀_re]; exact hs₀.2)
  have hτ₁_cont0 : ContinuousAt (fun z : ℂ => τ₁ ((s₀ : ℂ) + z)) 0 :=
    ContinuousAt.comp (g := τ₁) (f := fun z : ℂ => (s₀ : ℂ) + z)
      (by simpa using hτ_sm0.1.continuousAt) (continuous_const.add continuous_id).continuousAt
  have hτ₂_cont0 : ContinuousAt (fun z : ℂ => τ₂ ((s₀ : ℂ) + z)) 0 :=
    ContinuousAt.comp (g := τ₂) (f := fun z : ℂ => (s₀ : ℂ) + z)
      (by simpa using hτ_sm0.2.1.continuousAt) (continuous_const.add continuous_id).continuousAt
  have hτ₁_0 : τ₁ ((s₀ : ℂ) + 0) ∈ ball (0 : ℂ) 1 := by
    rw [add_zero, (datum.chart_real s₀).1]; exact hγin
  have hτ₂_0 : τ₂ ((s₀ : ℂ) + 0) ∈ ball (0 : ℂ) 1 := by
    rw [add_zero, (datum.chart_real s₀).2]; exact hγ'in
  obtain ⟨r₁a, hr₁a, hτ₁_in⟩ := Metric.eventually_nhds_iff.mp
    (hτ₁_cont0.preimage_mem_nhds (isOpen_ball.mem_nhds hτ₁_0))
  obtain ⟨r₁b, hr₁b, hτ₂_in⟩ := Metric.eventually_nhds_iff.mp
    (hτ₂_cont0.preimage_mem_nhds (isOpen_ball.mem_nhds hτ₂_0))
  set r₁ : ℝ := min (min s₀ (t₁ - s₀)) (min r₁a r₁b) with hr₁_def
  have hr₁ : 0 < r₁ := lt_min (lt_min hs₀.1 (sub_pos.mpr hs₀.2)) (lt_min hr₁a hr₁b)
  have hτ_in_ball : ∀ z ∈ ball (0 : ℂ) r₁,
      τ₁ ((s₀ : ℂ) + z) ∈ ball (0 : ℂ) 1 ∧ τ₂ ((s₀ : ℂ) + z) ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have hzn : dist z 0 < r₁ := mem_ball.mp hz
    exact ⟨hτ₁_in (lt_of_lt_of_le hzn ((min_le_right _ _).trans (min_le_left _ _))),
      hτ₂_in (lt_of_lt_of_le hzn ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hre_in_strip : ∀ z ∈ ball (0 : ℂ) r₁, 0 < ((s₀ : ℂ) + z).re ∧ ((s₀ : ℂ) + z).re < t₁ := by
    intro z hz
    have hzn : ‖z‖ < r₁ := mem_ball_zero_iff.mp hz
    have hre_d := Complex.abs_re_le_norm z
    have h1 : |z.re| < s₀ :=
      lt_of_le_of_lt hre_d (lt_of_lt_of_le hzn ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : |z.re| < t₁ - s₀ :=
      lt_of_le_of_lt hre_d (lt_of_lt_of_le hzn ((min_le_left _ _).trans (min_le_right _ _)))
    simp only [Complex.add_re, Complex.ofReal_re]
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
  have hSpos_at : ∀ z ∈ ball (0 : ℂ) r₁, ContDiffAt ℝ 2 Spos z := by
    intro z hz
    have hst := hre_in_strip z hz
    have hτ : ContDiffAt ℝ 2 τ₁ ((s₀ : ℂ) + z) :=
      (datum.chart_smooth ((s₀ : ℂ) + z) hst.1 hst.2).1.of_le (by simp)
    have hQat : ContDiffAt ℝ 2 Q_E (τ₁ ((s₀ : ℂ) + z)) :=
      (hQE_smooth.contDiffAt (hNopen.mem_nhds
        (hDN (ball_subset_closedBall (hτ_in_ball z hz).1)))).of_le (by simp)
    have hshift : ContDiffAt ℝ 2 (fun w : ℂ => (s₀ : ℂ) + w) z := contDiffAt_const.add contDiffAt_id
    exact ContDiffAt.comp (g := Q_E) (f := fun w : ℂ => τ₁ ((s₀ : ℂ) + w)) z hQat
      (ContDiffAt.comp (g := τ₁) (f := fun w : ℂ => (s₀ : ℂ) + w) z hτ hshift)
  have hSneg_at : ∀ z ∈ ball (0 : ℂ) r₁, ContDiffAt ℝ 2 Sneg z := by
    intro z hz
    have hst := hre_in_strip z hz
    have hτ : ContDiffAt ℝ 2 τ₂ ((s₀ : ℂ) + z) :=
      (datum.chart_smooth ((s₀ : ℂ) + z) hst.1 hst.2).2.1.of_le (by simp)
    have hQat : ContDiffAt ℝ 2 Q_E (τ₂ ((s₀ : ℂ) + z)) :=
      (hQE_smooth.contDiffAt (hNopen.mem_nhds
        (hDN (ball_subset_closedBall (hτ_in_ball z hz).2)))).of_le (by simp)
    have hshift : ContDiffAt ℝ 2 (fun w : ℂ => (s₀ : ℂ) + w) z := contDiffAt_const.add contDiffAt_id
    exact ContDiffAt.comp (g := Q_E) (f := fun w : ℂ => τ₂ ((s₀ : ℂ) + w)) z hQat
      (ContDiffAt.comp (g := τ₂) (f := fun w : ℂ => (s₀ : ℂ) + w) z hτ hshift)
  have hSpos_sm : ContDiffOn ℝ 2 Spos (ball 0 r₁) := fun z hz => (hSpos_at z hz).contDiffWithinAt
  have hSneg_sm : ContDiffOn ℝ 2 Sneg (ball 0 r₁) := fun z hz => (hSneg_at z hz).contDiffWithinAt
  -- Second derivative uniform bound on `closedBall 0 (r₁ / 2)`
  have hsub2 : closedBall (0 : ℂ) (r₁ / 2) ⊆ ball (0 : ℂ) r₁ := closedBall_subset_ball (half_lt_self hr₁)
  obtain ⟨Λ₂p, hΛ₂p⟩ := (isCompact_closedBall (0 : ℂ) (r₁ / 2)).exists_bound_of_continuousOn
    (((hSpos_sm.continuousOn_iteratedFDerivWithin le_rfl isOpen_ball.uniqueDiffOn).mono hsub2).congr
      fun z hz => (iteratedFDerivWithin_of_isOpen 2 isOpen_ball (hsub2 hz)).symm)
  obtain ⟨Λ₂n, hΛ₂n⟩ := (isCompact_closedBall (0 : ℂ) (r₁ / 2)).exists_bound_of_continuousOn
    (((hSneg_sm.continuousOn_iteratedFDerivWithin le_rfl isOpen_ball.uniqueDiffOn).mono hsub2).congr
      fun z hz => (iteratedFDerivWithin_of_isOpen 2 isOpen_ball (hsub2 hz)).symm)
  -- Derivatives at `0`: injectivity, crease agreement, and distinct ranges
  have htr := datum.transverse s₀ ⟨hs₀.1, hs₀.2.le⟩
  set X : ℂ → Fin 3 → ℝ := surfaceCartesianEquiv ∘ Q_E
  have hQE_back : Q_E = coordinateToEuclidean ∘ X := funext fun w => (surfaceEuclidean_toCartesian (Q_E w)).symm
  have hSpos_fderiv0 : fderiv ℝ Spos 0 =
      (coordinateToEuclidean.comp (fderiv ℝ X (γ s₀))).comp (fderiv ℝ τ₁ (s₀ : ℂ)) := by
    have hdτ : HasFDerivAt (fun z : ℂ => τ₁ ((s₀ : ℂ) + z)) (fderiv ℝ τ₁ (s₀ : ℂ)) 0 := by
      have h1 : HasFDerivAt τ₁ (fderiv ℝ τ₁ (s₀ : ℂ)) ((s₀ : ℂ) + 0) := by
        rw [add_zero]; exact (hτ_sm0.1.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun z : ℂ => (s₀ : ℂ) + z) (ContinuousLinearMap.id ℝ ℂ) 0 :=
        (hasFDerivAt_id (0 : ℂ)).const_add (s₀ : ℂ)
      have h3 := h1.comp (0 : ℂ) h2
      rw [ContinuousLinearMap.comp_id] at h3
      exact h3
    have hdX : HasFDerivAt X (fderiv ℝ X (γ s₀)) (τ₁ ((s₀ : ℂ) + 0)) := by
      rw [add_zero, (datum.chart_real s₀).1]; exact htr.1.hasFDerivAt
    have hdQE : HasFDerivAt Q_E (coordinateToEuclidean.comp (fderiv ℝ X (γ s₀))) (τ₁ ((s₀ : ℂ) + 0)) := by
      rw [hQE_back]; exact coordinateToEuclidean.hasFDerivAt.comp _ hdX
    exact (hdQE.comp 0 hdτ).fderiv
  have hSneg_fderiv0 : fderiv ℝ Sneg 0 =
      (coordinateToEuclidean.comp (fderiv ℝ X (γ' s₀))).comp (fderiv ℝ τ₂ (s₀ : ℂ)) := by
    have hdτ : HasFDerivAt (fun z : ℂ => τ₂ ((s₀ : ℂ) + z)) (fderiv ℝ τ₂ (s₀ : ℂ)) 0 := by
      have h1 : HasFDerivAt τ₂ (fderiv ℝ τ₂ (s₀ : ℂ)) ((s₀ : ℂ) + 0) := by
        rw [add_zero]; exact (hτ_sm0.2.1.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun z : ℂ => (s₀ : ℂ) + z) (ContinuousLinearMap.id ℝ ℂ) 0 :=
        (hasFDerivAt_id (0 : ℂ)).const_add (s₀ : ℂ)
      have h3 := h1.comp (0 : ℂ) h2
      rw [ContinuousLinearMap.comp_id] at h3
      exact h3
    have hdX : HasFDerivAt X (fderiv ℝ X (γ' s₀)) (τ₂ ((s₀ : ℂ) + 0)) := by
      rw [add_zero, (datum.chart_real s₀).2]; exact htr.2.1.hasFDerivAt
    have hdQE : HasFDerivAt Q_E (coordinateToEuclidean.comp (fderiv ℝ X (γ' s₀))) (τ₂ ((s₀ : ℂ) + 0)) := by
      rw [hQE_back]; exact coordinateToEuclidean.hasFDerivAt.comp _ hdX
    exact (hdQE.comp 0 hdτ).fderiv
  have hcoord_inj : Function.Injective coordinateToEuclidean := fun a b hab => by
    have := congrArg surfaceCartesianEquiv hab
    rwa [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at this
  have hSpos_inj0 : Function.Injective (fderiv ℝ Spos 0) := by
    rw [hSpos_fderiv0]
    exact (hcoord_inj.comp htr.2.2.1).comp hτ_sm0.2.2.1
  have hSneg_inj0 : Function.Injective (fderiv ℝ Sneg 0) := by
    rw [hSneg_fderiv0]
    exact (hcoord_inj.comp htr.2.2.2.1).comp hτ_sm0.2.2.2
  -- Crease agreement on `|x| < r₁`
  have hcrease : ∀ x : ℝ, |x| < r₁ → Spos x = Sneg x := by
    intro x hx
    have hmem : (x : ℂ) ∈ ball (0 : ℂ) r₁ := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have hst := hre_in_strip (x : ℂ) hmem
    simp only [Complex.add_re, Complex.ofReal_re] at hst
    dsimp only [Spos, Sneg]
    rw [show (s₀ : ℂ) + (x : ℂ) = ((s₀ + x : ℝ) : ℂ) by push_cast; rfl,
      (datum.chart_real (s₀ + x)).1, (datum.chart_real (s₀ + x)).2, hQE_back]
    exact congrArg coordinateToEuclidean (datum.double (s₀ + x) ⟨hst.1.le, hst.2.le⟩)
  have hcrease_fderiv0 : fderiv ℝ Spos 0 1 = fderiv ℝ Sneg 0 1 := by
    have hd1 : HasDerivAt (fun x : ℝ => Spos x) (fderiv ℝ Spos 0 1) 0 := by
      have h1 : HasFDerivAt Spos (fderiv ℝ Spos 0) ((0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_zero]
        exact ((hSpos_at 0 (mem_ball_self hr₁)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) 0 :=
        (hasDerivAt_id (0 : ℝ)).ofReal_comp.congr_deriv Complex.ofReal_one
      exact h1.comp_hasDerivAt (0 : ℝ) h2
    have hd2 : HasDerivAt (fun x : ℝ => Sneg x) (fderiv ℝ Sneg 0 1) 0 := by
      have h1 : HasFDerivAt Sneg (fderiv ℝ Sneg 0) ((0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_zero]
        exact ((hSneg_at 0 (mem_ball_self hr₁)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) 0 :=
        (hasDerivAt_id (0 : ℝ)).ofReal_comp.congr_deriv Complex.ofReal_one
      exact h1.comp_hasDerivAt (0 : ℝ) h2
    have hev : (fun x : ℝ => Spos x) =ᶠ[𝓝 (0 : ℝ)] (fun x : ℝ => Sneg x) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₁] with x hx
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
      exact hcrease x hx
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  -- Distinct ranges of `fderiv ℝ Spos 0` and `fderiv ℝ Sneg 0`
  have hrange_ne : LinearMap.range (fderiv ℝ Spos 0).toLinearMap ≠
      LinearMap.range (fderiv ℝ Sneg 0).toLinearMap := by
    intro heq
    have hsurj₁ : Function.Surjective (fderiv ℝ τ₁ (s₀ : ℂ)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := (fderiv ℝ τ₁ (s₀ : ℂ)).toLinearMap)).mp hτ_sm0.2.2.1
    have hsurj₂ : Function.Surjective (fderiv ℝ τ₂ (s₀ : ℂ)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := (fderiv ℝ τ₂ (s₀ : ℂ)).toLinearMap)).mp hτ_sm0.2.2.2
    apply htr.2.2.2.2
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hsurj₁ v
      have hmem : coordinateToEuclidean (fderiv ℝ X (γ s₀) v) ∈
          LinearMap.range (fderiv ℝ Spos 0).toLinearMap :=
        ⟨w, by rw [hSpos_fderiv0]; simp [hw]⟩
      rw [heq] at hmem
      obtain ⟨w', hw'⟩ := hmem
      refine ⟨fderiv ℝ τ₂ (s₀ : ℂ) w', ?_⟩
      rw [hSneg_fderiv0] at hw'
      exact hcoord_inj hw'
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hsurj₂ v
      have hmem : coordinateToEuclidean (fderiv ℝ X (γ' s₀) v) ∈
          LinearMap.range (fderiv ℝ Sneg 0).toLinearMap :=
        ⟨w, by rw [hSneg_fderiv0]; simp [hw]⟩
      rw [← heq] at hmem
      obtain ⟨w', hw'⟩ := hmem
      refine ⟨fderiv ℝ τ₁ (s₀ : ℂ) w', ?_⟩
      rw [hSpos_fderiv0] at hw'
      exact hcoord_inj hw'
  -- Uniform immersion bounds on `ball 0 r_p`, `ball 0 r_n`
  obtain ⟨r_p, hr_p, Λ_p, hΛ_p, himm_p⟩ :=
    osserman_glue_immersion_bound (hSpos_at 0 (mem_ball_self hr₁)) hSpos_inj0
  obtain ⟨r_n, hr_n, Λ_n, hΛ_n, himm_n⟩ :=
    osserman_glue_immersion_bound (hSneg_at 0 (mem_ball_self hr₁)) hSneg_inj0
  -- Strict fold angle at `0`, extended by continuity to `|x| < r_f`
  obtain ⟨hnpos_pos, hnneg_pos, hlt0⟩ :=
    osserman_glue_transverse_conormal_lt hSpos_inj0 hSneg_inj0 hcrease_fderiv0 hrange_ne
  have hnp0 : creaseConormal Spos 0 = fderiv ℝ Spos 0 I -
      (⟪fderiv ℝ Spos 0 I, fderiv ℝ Spos 0 1⟫ / ‖fderiv ℝ Spos 0 1‖ ^ 2) • fderiv ℝ Spos 0 1 := by
    simp [creaseConormal]
  have hnn0 : creaseConormal Sneg 0 = fderiv ℝ Sneg 0 I -
      (⟪fderiv ℝ Sneg 0 I, fderiv ℝ Spos 0 1⟫ / ‖fderiv ℝ Spos 0 1‖ ^ 2) • fderiv ℝ Spos 0 1 := by
    simp [creaseConormal, hcrease_fderiv0]
  rw [← hnp0] at hnpos_pos hlt0
  rw [← hnn0] at hnneg_pos hlt0
  set κ₀ : ℝ := ⟪creaseConormal Spos 0, creaseConormal Sneg 0⟫ /
      (‖creaseConormal Spos 0‖ * ‖creaseConormal Sneg 0‖) with hκ₀
  have hκ₀_lt1 : κ₀ < 1 := (div_lt_one (mul_pos hnpos_pos hnneg_pos)).mpr hlt0
  set cstar : ℝ := max 0 ((κ₀ + 1) / 2) with hcstar
  have hcstar_nn : 0 ≤ cstar := le_max_left _ _
  have hcstar_lt1 : cstar < 1 := max_lt one_pos (by linarith)
  have hcstar_gt : κ₀ < cstar := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set θ₀ : ℝ := Real.arccos cstar with hθ₀
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr hcstar_lt1
  have hθ₀_le : θ₀ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hcstar_nn
  have hcos_θ₀ : Real.cos θ₀ = cstar := Real.cos_arccos (by linarith) hcstar_lt1.le
  have hstrict0 : ⟪creaseConormal Spos 0, creaseConormal Sneg 0⟫ <
      Real.cos θ₀ * (‖creaseConormal Spos 0‖ * ‖creaseConormal Sneg 0‖) := by
    rw [hcos_θ₀]
    have h1 := mul_lt_mul_of_pos_right hcstar_gt (mul_pos hnpos_pos hnneg_pos)
    rwa [hκ₀, div_mul_cancel₀ _ (mul_pos hnpos_pos hnneg_pos).ne'] at h1
  -- Continuity of `x ↦ creaseConormal S x` at `0`
  have hT_ne : fderiv ℝ Spos 0 1 ≠ 0 := fun h0 =>
    one_ne_zero (hSpos_inj0 (h0.trans (map_zero _).symm))
  have hTn_ne : fderiv ℝ Sneg 0 1 ≠ 0 := by rwa [← hcrease_fderiv0]
  have hcont_c : ∀ {S : ℂ → 𝔼}, ContDiffAt ℝ 2 S 0 → fderiv ℝ S 0 1 ≠ 0 →
      ContinuousAt (creaseConormal S) 0 := by
    intro S hS hT0
    have hfd0 : ContinuousAt (fderiv ℝ S) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact (hS.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hfd : ContinuousAt (fun x : ℝ => fderiv ℝ S (x : ℂ)) 0 :=
      ContinuousAt.comp (g := fderiv ℝ S) (f := Complex.ofReal) hfd0
        Complex.continuous_ofReal.continuousAt
    have hI : ContinuousAt (fun x : ℝ => fderiv ℝ S (x : ℂ) I) 0 :=
      (ContinuousLinearMap.apply ℝ 𝔼 I).continuous.continuousAt.comp hfd
    have h1 : ContinuousAt (fun x : ℝ => fderiv ℝ S (x : ℂ) 1) 0 :=
      (ContinuousLinearMap.apply ℝ 𝔼 1).continuous.continuousAt.comp hfd
    have hden : ContinuousAt (fun x : ℝ => ‖fderiv ℝ S (x : ℂ) 1‖ ^ 2) 0 :=
      (continuous_norm.pow 2).continuousAt.comp h1
    have hden0 : ‖fderiv ℝ S ((0 : ℝ) : ℂ) 1‖ ^ 2 ≠ 0 := by
      rw [Complex.ofReal_zero]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hT0)
    have hcoef : ContinuousAt (fun x : ℝ => ⟪fderiv ℝ S (x : ℂ) I, fderiv ℝ S (x : ℂ) 1⟫ /
        ‖fderiv ℝ S (x : ℂ) 1‖ ^ 2) 0 :=
      (hI.inner h1).div hden hden0
    exact hI.sub (hcoef.smul h1)
  have hcp_cont := hcont_c (hSpos_at 0 (mem_ball_self hr₁)) hT_ne
  have hcn_cont := hcont_c (hSneg_at 0 (mem_ball_self hr₁)) hTn_ne
  have hgap_cont : ContinuousAt (fun x : ℝ =>
      Real.cos θ₀ * (‖creaseConormal Spos x‖ * ‖creaseConormal Sneg x‖) -
        ⟪creaseConormal Spos x, creaseConormal Sneg x⟫) 0 :=
    (continuousAt_const.mul ((hcp_cont.norm).mul (hcn_cont.norm))).sub (hcp_cont.inner hcn_cont)
  have hgap_pos : 0 < Real.cos θ₀ * (‖creaseConormal Spos 0‖ * ‖creaseConormal Sneg 0‖) -
      ⟪creaseConormal Spos 0, creaseConormal Sneg 0⟫ := sub_pos.mpr hstrict0
  obtain ⟨r_f, hr_f, hfold_ev⟩ := Metric.eventually_nhds_iff.mp
    (hgap_cont.eventually (Ioi_mem_nhds hgap_pos))
  -- Assemble `FoldModel` on `ball 0 r_m`
  set r_m : ℝ := min (r₁ / 2) (min r_p (min r_n r_f)) with hr_m_def
  have hr_m : 0 < r_m := lt_min (half_pos hr₁) (lt_min hr_p (lt_min hr_n hr_f))
  set Λ : ℝ := max 1 (max (max Λ₂p Λ₂n) (max Λ_p Λ_n)) with hΛ_def
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hrm_r12 : r_m ≤ r₁ / 2 := min_le_left _ _
  have hrm_r1 : r_m ≤ r₁ := hrm_r12.trans (half_le_self hr₁.le)
  have hrm_rp : r_m ≤ r_p := (min_le_right _ _).trans (min_le_left _ _)
  have hrm_rn : r_m ≤ r_n := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrm_rf : r_m ≤ r_f := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r_m, θ₀, Λ, ?_, fun z hz =>
    ⟨ball_subset_closedBall (hτ_in_ball z (ball_subset_ball hrm_r1 hz)).1,
     ball_subset_closedBall (hτ_in_ball z (ball_subset_ball hrm_r1 hz)).2⟩⟩
  exact
    { positiveρ₀ := hr_m
      positiveθ₀ := hθ₀_pos
      rightAngle := hθ₀_le
      positiveΛ := hΛ_pos
      smoothpos := hSpos_sm.mono (ball_subset_ball hrm_r1)
      smoothneg := hSneg_sm.mono (ball_subset_ball hrm_r1)
      secondpos := fun z hz =>
        (hΛ₂p z (ball_subset_closedBall (ball_subset_ball hrm_r12 hz))).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      secondneg := fun z hz =>
        (hΛ₂n z (ball_subset_closedBall (ball_subset_ball hrm_r12 hz))).trans
          ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      immersionpos := fun z hz w =>
        (himm_p z (ball_subset_ball hrm_rp hz) w).trans
          (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))
      immersionneg := fun z hz w =>
        (himm_n z (ball_subset_ball hrm_rn hz) w).trans
          (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))
      crease := fun x hx => hcrease x (lt_of_lt_of_le hx hrm_r1)
      folded := fun x hx => by
        have hpos := hfold_ev (by rw [dist_zero_right, Real.norm_eq_abs]; exact lt_of_lt_of_le hx hrm_rf)
        linarith }

end FoldModelHelpers

/-! ### Closing `IsTubeRegionBarrier.OssermanGlue` -/

section OssermanGlueClosure

/-- **Closure of `IsTubeRegionBarrier.OssermanGlue` (hypothesis (i) of `T_I`).**
Every F6 Morrey disk of a tube region barrier `h` spanning `γU` admits no tame Osserman
double-point arc. -/
theorem IsTubeRegionBarrier.ossermanGlue {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) (γU : freeLoop h.positive) :
    h.OssermanGlue γU := by
  intro q Q hq hQ coreQ _ z₀ hz₀ t₁ γ γ' τ₁ τ₂ ζ ψ θ wrot ρ R_arc datum tame
  -- Global conformal and restricted-Euclidean Lipschitz bounds for `diskExtension q`
  obtain ⟨K, huL, huA⟩ := tube_morrey_lip_diskExtension h hQ
  -- Shorten `[0, t₁]` to `[0, t₁']` so both arcs stay inside `closedBall 0 1`
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  obtain ⟨t₁', ht₁', hnear⟩ := datum.shrink ((1 - ‖z₀‖) / 2) (half_pos (sub_pos.mpr hz₀_lt))
  obtain ⟨datum', tame'⟩ := tube_arc_tame_restrict datum tame ht₁'.1 ht₁'.2
  have hdoubleU : ∀ s ∈ Icc 0 t₁', diskExtension q (γ s) = diskExtension q (γ' s) := by
    intro s hs
    have hγ1 : γ s ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖γ s - z₀‖ < (1 - ‖z₀‖) / 2 := by rw [← dist_eq_norm]; exact (hnear s hs).1
      have htri := norm_add_le (γ s - z₀) z₀
      rw [sub_add_cancel] at htri
      linarith
    have hγ'1 : γ' s ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖γ' s - z₀‖ < (1 - ‖z₀‖) / 2 := by rw [← dist_eq_norm]; exact (hnear s hs).2
      have htri := norm_add_le (γ' s - z₀) z₀
      rw [sub_add_cancel] at htri
      linarith
    have he1 : diskExtension q (γ s) = Q (γ s) :=
      (diskExtension_coe q ⟨γ s, hγ1⟩).trans (hQ.1 ⟨γ s, hγ1⟩).symm
    have he2 : diskExtension q (γ' s) = Q (γ' s) :=
      (diskExtension_coe q ⟨γ' s, hγ'1⟩).trans (hQ.1 ⟨γ' s, hγ'1⟩).symm
    rw [he1, he2]
    apply Subtype.ext
    have hd := congrArg coordinateToEuclidean (datum'.double s hs)
    simpa only [Function.comp_apply, surfaceEuclidean_toCartesian] using hd
  -- Build the non-degenerate equal-area V-slit exchange competitor with fold factorization
  obtain ⟨r_surg, v, L₀, s₀, p, ρ₀, ψf, φf, Kψ, _hr_surg, hbr, hvL, heq, himage, hsameArea,
      hs₀, hγin, hγ'in, hρ₀, hKψ, hinside, hchart, hfold⟩ :=
    tube_vslit_exchange_competitor
      (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth h.positive h.mem_positive)
      ((euclideanMetric (E := 𝔼)).restrictOpen h.positive)
      huL huA hz₀ datum' tame' hdoubleU
  -- Build `FoldModel` for the two smooth half-sheets `Spos`, `Sneg` at `s₀`
  obtain ⟨r_m, θ₀, Λ, hmodel, hτ_in⟩ := osserman_glue_foldModel h hQ datum' hs₀ hγin hγ'in
  -- Shrink `ρ₀` to `ρ₀'` so `ρ₀' / Kψ ≤ r_m` and `ψf '' closedBall p ρ₀' ⊆ ball 0 r_m`
  have hKψ_pos : (0 : ℝ) < Kψ := by exact_mod_cast hKψ
  set ρ₀' : ℝ := min ρ₀ (min (r_m * (Kψ : ℝ)) (r_m / ((Kψ : ℝ) + 1))) with hρ₀'_def
  have hρ₀'_pos : 0 < ρ₀' :=
    lt_min hρ₀ (lt_min (mul_pos hmodel.positiveρ₀ hKψ_pos) (div_pos hmodel.positiveρ₀ (by positivity)))
  have hρ₀'_le : ρ₀' ≤ ρ₀ := min_le_left _ _
  have hdiv_le : ρ₀' / (Kψ : ℝ) ≤ r_m :=
    (div_le_iff₀ hKψ_pos).mpr ((min_le_right _ _).trans (min_le_left _ _))
  have hchart' := vslit_chart_shrink hρ₀'_pos hρ₀'_le hchart
  have hmodel' := osserman_glue_foldModel_mono hmodel (div_pos hρ₀'_pos hKψ_pos) hdiv_le
  have hinside' : closedBall p ρ₀' ⊆ ball z₀ r_surg :=
    (closedBall_subset_closedBall hρ₀'_le).trans hinside
  have hfold' : ∀ z ∈ closedBall p ρ₀',
      (v z : 𝔼) = foldMap (fun y => (Q (τ₁ ((s₀ : ℂ) + y)) : 𝔼))
        (fun y => (Q (τ₂ ((s₀ : ℂ) + y)) : 𝔼)) (ψf z) := by
    intro z hz
    have hψin : ψf z ∈ ball (0 : ℂ) r_m := by
      rw [mem_ball_zero_iff]
      have h1 := hchart.1.dist_le_mul z p
      rw [hchart.2.2.1, dist_zero_right] at h1
      have h2 : dist z p ≤ r_m / ((Kψ : ℝ) + 1) :=
        (mem_closedBall.mp hz).trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖ψf z‖ ≤ (Kψ : ℝ) * dist z p := h1
        _ ≤ (Kψ : ℝ) * (r_m / ((Kψ : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 hKψ_pos.le
        _ < ((Kψ : ℝ) + 1) * (r_m / ((Kψ : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hmodel.positiveρ₀ (by positivity))
        _ = r_m := mul_div_cancel₀ _ (by positivity)
    obtain ⟨hτ₁_cl, hτ₂_cl⟩ := hτ_in (ψf z) hψin
    have hvz := hfold z (closedBall_subset_closedBall hρ₀'_le hz)
    rw [hvz]
    dsimp only [foldMap]
    split_ifs
    · exact congrArg Subtype.val ((diskExtension_coe q ⟨_, hτ₁_cl⟩).trans (hQ.1 ⟨_, hτ₁_cl⟩).symm)
    · exact congrArg Subtype.val ((diskExtension_coe q ⟨_, hτ₂_cl⟩).trans (hQ.1 ⟨_, hτ₂_cl⟩).symm)
  exact tube_morrey_lip_fold_contradiction h hq hQ hbr
    (fun z _ => tube_morrey_lip_core h hQ coreQ z) hvL heq himage hsameArea hinside' hchart'
    hmodel' hfold'

end OssermanGlueClosure

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.osserman_glue_foldModel_mono
#print axioms TwoAxisHelicoid.osserman_glue_transverse_conormal_lt
#print axioms TwoAxisHelicoid.osserman_glue_immersion_bound
#print axioms TwoAxisHelicoid.osserman_glue_foldModel
#print axioms TwoAxisHelicoid.IsTubeRegionBarrier.ossermanGlue
