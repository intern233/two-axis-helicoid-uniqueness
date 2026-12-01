import TwoAxisHelicoid.ThinSlabPropII13Regions
import TwoAxisHelicoid.ThinSlabPropII13RayOrder

/-!
# Thin-slab CM IV Prop II.1.3 nesting base geometry & Far-Case vertical exclusion

Proves the geometric foundations for the Prop II.1.3 nesting theorem (`hnest`):
1. `thinSlab_nested_y'_not_Ehat`: `y' ∉ B.oh.Ehat` in both Far and Near regimes.
2. `thinSlab_nested_closure_D'_sub_D`: `B'.base.R_out + D < B.base.R_out` and
   `closure B'.base.D ⊆ B.base.D`.
3. `thinSlab_nested_vertical_gap_le`: `|Y y' 2 - Y y 2| ≤ (1 / 1900) * B'.base.R_out`
   from the slab-thickness bound `β₀ * r ≤ (1 / (16000 * C₂)) * R_loc'`.
4. `thinSlab_nested_far_bigOverlap_bounds`: in Far Big-Overlap (`4 * s < D` and
   `(7/8) D ≤ B'.base.R_out ∨ D - (11/10) s ≤ B'.base.R_out`), proves
   `(3 / 2) * D < R_loc / (5 * C₂)` and `(144 / 100) * D < R_loc' / (2 * C₂)`.
5. `thinSlab_nested_far_not_above`: rules out `(3 / 4) * D < Y y' 2 - Y y 2` in Far Big-Overlap
   by stepping inward to `s' / 3` and outward to `r_mid = (35 / 100) * D` inside `ℬ̄_{D/2}(y') ⊆ Σ₋`,
   where `dist (Y q_mid) (Y y) > D > 4 * s` directly contradicts `B.oh.below_graph`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open DifferentialGeometry MeasureTheory Bundle
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 0. General-`N` angular & radial intrinsic-distance estimates on `g.Ψ` -/

theorem thinSlab_graph_intrinsicEDist_angular_le {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (hs : 0 < s) (hε0 : 0 ≤ ε) (hε1000 : ε ≤ 1 / 1000) {ρ θ₁ θ₂ : ℝ}
    (hρ_lo : s / 4 < ρ) (hρ_hi : ρ < R_loc / (2 * C₂))
    (hθ₁_lo : g.α < θ₁) (hθ₁_hi : θ₁ < g.α + 2 * Real.pi * (N : ℝ))
    (hθ₂_lo : g.α < θ₂) (hθ₂_hi : θ₂ < g.α + 2 * Real.pi * (N : ℝ)) :
    thinSlabIntrinsicEDist d
      (g.Ψ ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I))
      (g.Ψ ((Real.log ρ : ℂ) + (θ₂ : ℂ) * I)) ≤
      ENNReal.ofReal ((101 / 100) * ρ * |θ₂ - θ₁|) := by
  have hρ_pos : 0 < ρ := lt_trans (by positivity) hρ_lo
  let γ_w : ℝ → ℂ := fun τ => (Real.log ρ : ℂ) + ((θ₁ + τ * (θ₂ - θ₁) : ℝ) : ℂ) * I
  have hγ_sm : ContDiff ℝ ∞ γ_w := by
    change ContDiff ℝ ∞ (fun τ : ℝ => (Real.log ρ : ℂ) + (Complex.ofRealCLM (θ₁ + τ * (θ₂ - θ₁))) * I)
    fun_prop
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_w t ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro t ht
    refine ⟨by simp [γ_w]; exact Real.log_lt_log (by positivity) hρ_lo,
      by simp [γ_w]; exact Real.log_lt_log hρ_pos hρ_hi, ?_, ?_⟩
    · simp only [γ_w, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, zero_add, add_zero]
      by_cases hle : θ₁ ≤ θ₂ <;> nlinarith only [hθ₁_lo, hθ₂_lo, ht.1, ht.2, hle]
    · simp only [γ_w, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, zero_add, add_zero]
      by_cases hle : θ₁ ≤ θ₂ <;> nlinarith only [hθ₁_hi, hθ₂_hi, ht.1, ht.2, hle]
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (fun τ : ℝ => coordinateToEuclidean (logarithmicGraph g.u (γ_w τ))) t‖ ≤
        (101 / 100) * ρ * |θ₂ - θ₁| := by
    intro t ht
    set zt := γ_w t
    have hzt := hγ_mem t ht
    have hline : HasDerivAt γ_w (((θ₂ - θ₁ : ℝ) : ℂ) * I) t := by
      have h1 : HasDerivAt (fun τ : ℝ => θ₁ + τ * (θ₂ - θ₁)) (θ₂ - θ₁) t := by
        simpa using ((hasDerivAt_id t).mul_const (θ₂ - θ₁)).const_add θ₁
      simpa [γ_w] using (h1.ofReal_comp.mul_const I).const_add (Real.log ρ : ℂ)
    have hdu := (g.mg.smooth zt hzt).differentiableAt (by simp)
    have hd_lg : HasDerivAt (fun τ : ℝ => logarithmicGraph g.u (γ_w τ))
        (fderiv ℝ (logarithmicGraph g.u) zt (((θ₂ - θ₁ : ℝ) : ℂ) * I)) t := by
      have h := ((logarithmicGraph_contDiffAt (g.mg.smooth zt hzt)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def] using h
    have hd_euc := (coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt t hd_lg).deriv
    change deriv (fun τ : ℝ => coordinateToEuclidean (logarithmicGraph g.u (γ_w τ))) t = _ at hd_euc
    rw [hd_euc, logarithmicGraph_fderiv hdu]
    have hre_zt : zt.re = Real.log ρ := by simp [zt, γ_w]
    have hnorm_e : ‖(((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt‖ = ρ * |θ₂ - θ₁| := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one,
        Complex.norm_exp, hre_zt, Real.exp_log hρ_pos]; ring
    have hg := g.mg.gradient zt hzt
    have hesq : Real.exp (2 * zt.re) = ρ ^ 2 := by
      rw [hre_zt, show 2 * Real.log ρ = Real.log ρ + Real.log ρ by ring, Real.exp_add, Real.exp_log hρ_pos]; ring
    rw [hesq] at hg
    have hI_sq : fderiv ℝ g.u zt I ^ 2 ≤ (ε * ρ) ^ 2 := by nlinarith only [hg, sq_nonneg (fderiv ℝ g.u zt 1)]
    have hsm : fderiv ℝ g.u zt (((θ₂ - θ₁ : ℝ) : ℂ) * I) = (θ₂ - θ₁) * fderiv ℝ g.u zt I := by
      rw [show ((θ₂ - θ₁ : ℝ) : ℂ) * I = (θ₂ - θ₁) • I by simp [Complex.real_smul], map_smul, smul_eq_mul]
    have hdu_sq : fderiv ℝ g.u zt (((θ₂ - θ₁ : ℝ) : ℂ) * I) ^ 2 ≤ (ε * (ρ * |θ₂ - θ₁|)) ^ 2 := by
      have h2 : (θ₂ - θ₁) ^ 2 = |θ₂ - θ₁| ^ 2 := (sq_abs _).symm
      rw [hsm, mul_pow, h2]
      have h1 : |θ₂ - θ₁| ^ 2 * fderiv ℝ g.u zt I ^ 2 ≤ |θ₂ - θ₁| ^ 2 * (ε * ρ) ^ 2 :=
        mul_le_mul_of_nonneg_left hI_sq (sq_nonneg _)
      linarith only [h1, show |θ₂ - θ₁| ^ 2 * (ε * ρ) ^ 2 = (ε * (ρ * |θ₂ - θ₁|)) ^ 2 by ring]
    have hnorm_sq : ‖coordinateToEuclidean ![((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).re,
        ((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).im,
        fderiv ℝ g.u zt (((θ₂ - θ₁ : ℝ) : ℂ) * I)]‖ ^ 2 ≤ ((101 / 100) * ρ * |θ₂ - θ₁|) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hreim : ((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).re ^ 2 +
          ((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).im ^ 2 = (ρ * |θ₂ - θ₁|) ^ 2 := by
        have h1 : ‖(((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt‖ ^ 2 =
            ((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).re ^ 2 +
            ((((θ₂ - θ₁ : ℝ) : ℂ) * I) * exp zt).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [← h1, hnorm_e]
      have hε_sq : ε ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hε0 hε1000 2
      have hdu2 : fderiv ℝ g.u zt (((θ₂ - θ₁ : ℝ) : ℂ) * I) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 * (ρ * |θ₂ - θ₁|) ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg (ρ * |θ₂ - θ₁|))
        linarith only [hdu_sq, h3, show (ε * (ρ * |θ₂ - θ₁|)) ^ 2 = ε ^ 2 * (ρ * |θ₂ - θ₁|) ^ 2 by ring]
      nlinarith only [hreim, hdu2, sq_nonneg (ρ * |θ₂ - θ₁|)]
    exact le_of_sq_le_sq hnorm_sq (by positivity)
  have hres := g.intrinsicEDist_curve_le (by positivity) hγ_sm hγ_mem hspeed
  simpa [γ_w] using hres

theorem thinSlab_graph_intrinsicEDist_radial_le {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (hs : 0 < s) (hε0 : 0 ≤ ε) (hε1000 : ε ≤ 1 / 1000) {ρ₁ ρ₂ θ : ℝ}
    (hρ₁_lo : s / 4 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂_hi : ρ₂ < R_loc / (2 * C₂))
    (hθ_lo : g.α < θ) (hθ_hi : θ < g.α + 2 * Real.pi * (N : ℝ)) :
    thinSlabIntrinsicEDist d
      (g.Ψ ((Real.log ρ₁ : ℂ) + (θ : ℂ) * I))
      (g.Ψ ((Real.log ρ₂ : ℂ) + (θ : ℂ) * I)) ≤
      ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁)) := by
  have hρ₁_pos : 0 < ρ₁ := lt_trans (by positivity) hρ₁_lo
  let r_fun : ℝ → ℝ := fun τ => ρ₁ + τ * (ρ₂ - ρ₁)
  let γ_w : ℝ → ℂ := fun τ => (Real.log (r_fun τ) : ℂ) + (θ : ℂ) * I
  have hr_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r_fun t := fun t ht => by
    dsimp [r_fun]; nlinarith only [hρ₁_pos, hρ₁₂, ht.1]
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_w t ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro t ht
    have hlo : s / 4 < r_fun t := by dsimp [r_fun]; nlinarith only [hρ₁_lo, hρ₁₂, ht.1]
    have hhi : r_fun t < R_loc / (2 * C₂) := by dsimp [r_fun]; nlinarith only [hρ₂_hi, hρ₁₂, ht.2]
    exact ⟨by simp [γ_w]; exact Real.log_lt_log (by positivity) hlo,
      by simp [γ_w]; exact Real.log_lt_log (hr_pos t ht) hhi,
      by simpa [γ_w] using hθ_lo, by simpa [γ_w] using hθ_hi⟩
  have hγ_sm_at : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ_w t := fun t ht => by
    have hr_sm : ContDiffAt ℝ ∞ r_fun t := by dsimp [r_fun]; fun_prop
    have hlog_sm : ContDiffAt ℝ ∞ (fun τ => Real.log (r_fun τ)) t :=
      (Real.contDiffAt_log.mpr (hr_pos t ht).ne').comp t hr_sm
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp t hlog_sm).add contDiffAt_const
  let instT3 : T3Space M := d.closedEmbedding.isEmbedding.t3Space
  let instRB : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨(euclideanImmersionMetric (coordinateToEuclidean ∘ Y)
      (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d)).toRiemannianMetric⟩
  let γ : ℝ → M := g.Ψ ∘ γ_w
  have hγ_at : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ t := fun t ht =>
    ((g.contMDiffAt_Ψ (hγ_mem t ht)).of_le (by simp)).comp t ((hγ_sm_at t ht).contMDiffAt.of_le (by simp))
  have hdist : riemannianEDist 𝓘(ℝ,ℂ) (γ 0) (γ 1) ≤ pathELength 𝓘(ℝ,ℂ) γ 0 1 :=
    riemannianEDist_le_pathELength (fun t ht => (hγ_at t ht).contMDiffWithinAt) rfl rfl zero_le_one
  have hγ0 : γ 0 = g.Ψ ((Real.log ρ₁ : ℂ) + (θ : ℂ) * I) := by simp [γ, γ_w, r_fun]
  have hγ1 : γ 1 = g.Ψ ((Real.log ρ₂ : ℂ) + (θ : ℂ) * I) := by simp [γ, γ_w, r_fun]
  rw [← hγ0, ← hγ1]
  change riemannianEDist 𝓘(ℝ,ℂ) (γ 0) (γ 1) ≤ ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁))
  refine hdist.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ₑ ≤ ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁)) := by
    intro t ht
    set zt := γ_w t
    have hzt := hγ_mem t ht
    have hrt := hr_pos t ht
    have hnorm1 : ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ =
        ‖mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1)‖ :=
      euclideanImmersionMetric_norm (coordinateToEuclidean ∘ Y)
        (thinSlabEuclideanSmooth d) (thinSlabEuclideanImmersion d) (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1)
    have hcomp : mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1) =
        deriv (fun τ : ℝ => coordinateToEuclidean (Y (γ τ))) t := by
      rw [← mvfderiv_comp_apply t ((thinSlabEuclideanSmooth d).mdifferentiable one_ne_zero (γ t))
        ((hγ_at t ht).mdifferentiableAt one_ne_zero), mvfderiv, mfderiv_eq_fderiv]; rfl
    have hev : (fun τ : ℝ => coordinateToEuclidean (Y (γ τ))) =ᶠ[𝓝 t]
        fun τ : ℝ => coordinateToEuclidean (Y y) +
          coordinateToEuclidean (g.T.symm (logarithmicGraph g.u (γ_w τ))) := by
      have hΩ_open : IsOpen (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :=
        isOpen_almostFlatLogRegion _ _ _ _
      filter_upwards [(hγ_sm_at t ht).continuousAt.eventually (hΩ_open.mem_nhds hzt)] with τ hτ
      have hgr := congrArg g.T.symm (g.mg.graph (γ_w τ) hτ)
      simp only [ContinuousLinearEquiv.symm_apply_apply] at hgr
      have hY : Y (γ τ) = Y y + g.T.symm (logarithmicGraph g.u (γ_w τ)) := by
        ext j; have hj := congrFun hgr j; simp only [Pi.sub_apply] at hj; simp [γ, Pi.add_apply]; linarith only [hj]
      rw [hY, map_add]
    have hline : HasDerivAt γ_w (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) t := by
      have h1 : HasDerivAt r_fun (ρ₂ - ρ₁) t := by
        simpa [r_fun] using ((hasDerivAt_id t).mul_const (ρ₂ - ρ₁)).const_add ρ₁
      have h2 : HasDerivAt (fun τ => Real.log (r_fun τ)) ((ρ₂ - ρ₁) / r_fun t) t := by
        simpa [div_eq_mul_inv] using h1.log hrt.ne'
      simpa [γ_w] using h2.ofReal_comp.add_const ((θ : ℂ) * I)
    have hdu := (g.mg.smooth zt hzt).differentiableAt (by simp)
    have hd_lg : HasDerivAt (fun τ : ℝ => logarithmicGraph g.u (γ_w τ))
        (fderiv ℝ (logarithmicGraph g.u) zt (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ)) t := by
      have h := ((logarithmicGraph_contDiffAt (g.mg.smooth zt hzt)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def] using h
    have hderiv_eq : deriv (fun τ : ℝ => coordinateToEuclidean (Y (γ τ))) t =
        coordinateToEuclidean (g.T.symm (fderiv ℝ (logarithmicGraph g.u) zt (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ))) := by
      rw [hev.deriv_eq, deriv_const_add]
      have h1 := ((coordinateToEuclidean.comp g.T.symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hd_lg).deriv
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h1
    have hre_zt : zt.re = Real.log (r_fun t) := by simp [zt, γ_w]
    have hnorm_e : ‖(((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt‖ = ρ₂ - ρ₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hρ₁₂) hrt.le),
        Complex.norm_exp, hre_zt, Real.exp_log hrt, div_mul_cancel₀ _ hrt.ne']
    have hg := g.mg.gradient zt hzt
    have hesq : Real.exp (2 * zt.re) = r_fun t ^ 2 := by
      rw [hre_zt, show 2 * Real.log (r_fun t) = Real.log (r_fun t) + Real.log (r_fun t) by ring,
        Real.exp_add, Real.exp_log hrt]; ring
    rw [hesq] at hg
    have h1_sq : fderiv ℝ g.u zt 1 ^ 2 ≤ (ε * r_fun t) ^ 2 := by
      nlinarith only [hg, sq_nonneg (fderiv ℝ g.u zt I)]
    have hsm : fderiv ℝ g.u zt (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) = ((ρ₂ - ρ₁) / r_fun t) * fderiv ℝ g.u zt 1 := by
      rw [show (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) = ((ρ₂ - ρ₁) / r_fun t) • (1 : ℂ) by simp [Complex.real_smul],
        map_smul, smul_eq_mul]
    have hdu_sq : fderiv ℝ g.u zt (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) ^ 2 ≤ (ε * (ρ₂ - ρ₁)) ^ 2 := by
      rw [hsm, mul_pow]
      have h1 := mul_le_mul_of_nonneg_left h1_sq (sq_nonneg ((ρ₂ - ρ₁) / r_fun t))
      have h2 : ((ρ₂ - ρ₁) / r_fun t) ^ 2 * (ε * r_fun t) ^ 2 = (ε * (ρ₂ - ρ₁)) ^ 2 := by
        field_simp [hrt.ne']
      linarith only [h1, h2]
    have hnorm_sq : ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ ^ 2 ≤ ((101 / 100) * (ρ₂ - ρ₁)) ^ 2 := by
      rw [hnorm1, hcomp, hderiv_eq, orthogonal_coord_norm_eq (orthogonal_symm g.mg.orthogonal),
        logarithmicGraph_fderiv hdu, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hreim : ((((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt).re ^ 2 +
          ((((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt).im ^ 2 = (ρ₂ - ρ₁) ^ 2 := by
        have h1 : ‖(((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt‖ ^ 2 =
            ((((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt).re ^ 2 +
            ((((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) * exp zt).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [← h1, hnorm_e]
      have hε_sq : ε ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hε0 hε1000 2
      have hdu2 : fderiv ℝ g.u zt (((ρ₂ - ρ₁) / r_fun t : ℝ) : ℂ) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 * (ρ₂ - ρ₁) ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg (ρ₂ - ρ₁))
        linarith only [hdu_sq, h3, show (ε * (ρ₂ - ρ₁)) ^ 2 = ε ^ 2 * (ρ₂ - ρ₁) ^ 2 by ring]
      nlinarith only [hreim, hdu2, sq_nonneg (ρ₂ - ρ₁)]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_of_sq_le_sq hnorm_sq (by nlinarith only [hρ₁₂]))
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁)) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁)) * volume (Icc (0 : ℝ) 1) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal ((101 / 100) * (ρ₂ - ρ₁)) := by simp [Real.volume_Icc]

/-! ## 1. `y' ∉ B.oh.Ehat` and `closure B'.base.D ⊆ B.base.D` -/

theorem thinSlab_nested_y'_not_Ehat
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g)
    (hcase :
      (4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ∧
       dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂)) ∨
      (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < 8 * s ∧
       y' ∉ thinSlabExtrinsicBallComponent Y V y (8 * s))) :
    y' ∉ B.oh.Ehat := by
  intro hE
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  rcases hcase with ⟨hfar, h32, hlt⟩ | ⟨hlt8, hnot8⟩
  · have hscale4 : 4 * C₂ * s < R_loc := by
      have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
      nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
    have hbd := thin_slab_Ehat_curvature_bound g B.oh (by omega) hs_pos hC₂_pos hscale4
      hε_pos.le hε_milli (by linarith only [hNε]) hE (by linarith only [hfar, hs_pos]) hlt
    rw [hp'.scale_eq] at hbd
    have hmul : 32 * C₁ ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) * (C₁ / s') := by
      have h1 := mul_le_mul_of_nonneg_right h32 (div_nonneg (by linarith only [hC₁]) hs'_pos.le)
      have h2 : 32 * s' * (C₁ / s') = 32 * C₁ := by field_simp [hs'_pos.ne']
      linarith only [h1, h2]
    linarith only [hbd, hmul, hC₁]
  · exact hnot8 (B.oh.Ehat_inner_sub_comp y' hE hlt8)

theorem thinSlab_nested_closure_D'_sub_D
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hC₂ : 8 ≤ C₂)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hR_nest : R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc)
    (hy'_sm : y' ∈ B.oh.SigmaMinus) :
    B'.base.R_out + dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < B.base.R_out ∧
      closure B'.base.D ⊆ B.base.D := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  set D : ℝ := dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
  have hrad_lt : B'.base.R_out + D < B.base.R_out := by
    have hdiv : R_loc' / (4 * C₂) + (D + s) ≤ R_loc / (4 * C₂) := by
      have h4 : (0 : ℝ) < 4 * C₂ := by positivity
      rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ h4]
      linarith only [hR_nest]
    linarith only [B'.base.R_out_mem.2, B.base.R_out_mem.1, hdiv, hs'_pos]
  refine ⟨hrad_lt, ?_⟩
  have hy'_D : y' ∈ B.base.D := by
    rw [B.SigmaMinus_eq] at hy'_sm
    split_ifs at hy'_sm with h
    · exact B.sp.W_low_sub_D (B.sp.U_low_eq ▸ hy'_sm).1
    · exact B.sp.W_high_sub_D (B.sp.U_high_eq ▸ hy'_sm).1
  have hcl_sub : closure B'.base.D ⊆
      V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) B.base.R_out := by
    intro q hq
    have hqV : q ∈ V := B'.base.D_cl_sub_V hq
    have hle' : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y')) ≤ B'.base.R_out :=
      closure_minimal (fun p hp => (mem_ball.mp (B'.base.D_maps hp)).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const)
          continuous_const) hq
    refine ⟨hqV, mem_ball.mpr ?_⟩
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y'))
      (coordinateToEuclidean (Y y))
    change dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < B.base.R_out
    linarith only [htri, hle', hrad_lt]
  have hD'_conn : IsPreconnected (closure B'.base.D) := by
    rw [B'.base.D_eq]
    exact isPreconnected_connectedComponentIn.closure
  have hsub_cc : closure B'.base.D ⊆
      connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) B.base.R_out) y' :=
    hD'_conn.subset_connectedComponentIn (subset_closure B'.base.y_in_D) hcl_sub
  have hy'_cc : y' ∈ connectedComponentIn
      (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) B.base.R_out) y := by
    rwa [← thinSlabExtrinsicBallComponent, ← B.base.D_eq]
  have heq_cc := connectedComponentIn_eq hy'_cc
  rw [B.base.D_eq, thinSlabExtrinsicBallComponent, heq_cc]
  exact hsub_cc

/-! ## 2. Slab-thickness vertical bound & Far Big-Overlap radius bounds -/

theorem thinSlab_nested_vertical_gap_le
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s' R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hC₂ : 8 ≤ C₂)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    (hβ' : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc')
    (hyV : y ∈ V)
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B' : ThinSlabRegionsBundle d g') :
    |Y y' 2 - Y y 2| ≤ (1 / 1900 : ℝ) * B'.base.R_out := by
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs'_out4 : 50 * s' < R_loc' / (4 * C₂) := by
    have h1 : 8 * C₂ * 100 * s' ≤ 8 * C₂ * thinSlabPropII13C0 * s' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs'_pos.le
    have h2 : 100 * s' < R_loc' / (2 * C₂) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
      nlinarith only [h1.trans_lt hscale', hC₂_pos, hs'_pos]
    linarith only [h2, show R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) by ring]
  have hy'V : y' ∈ V := B'.base.D_cl_sub_V (subset_closure B'.base.y_in_D)
  have h1 : |Y y' 2| ≤ β₀ * r := d.slab y' (subset_closure hy'V)
  have h2 : |Y y 2| ≤ β₀ * r := d.slab y (subset_closure hyV)
  have hgap : |Y y' 2 - Y y 2| ≤ (1 / 2000 : ℝ) * (R_loc' / (4 * C₂)) := by
    have htri := abs_sub (Y y' 2) (Y y 2)
    have heq : 2 * ((1 / (16000 * C₂)) * R_loc') = (1 / 2000 : ℝ) * (R_loc' / (4 * C₂)) := by
      field_simp [hC₂_pos.ne']; ring
    linarith only [htri, h1, h2, hβ', heq]
  have hR_lb : (49 / 50 : ℝ) * (R_loc' / (4 * C₂)) < B'.base.R_out := by
    linarith only [B'.base.R_out_mem.1, hs'_out4, hs'_pos]
  nlinarith only [hgap, hR_lb, hs'_out4, hs'_pos]

theorem thinSlab_nested_far_bigOverlap_bounds
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B' : ThinSlabRegionsBundle d g')
    (hR_nest : R_loc' + 4 * C₂ * (dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) + s) ≤ R_loc)
    (hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (hbig : (7 / 8 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) ≤ B'.base.R_out ∨
      dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) - (11 / 10 : ℝ) * s ≤ B'.base.R_out) :
    dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) * 3 / 2 < R_loc / (5 * C₂) ∧
      (144 / 100 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < R_loc' / (2 * C₂) := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  set D : ℝ := dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
  have hD_pos : 0 < D := by linarith only [hfar, hs_pos]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hR5_gt : 40 * s < R_loc / (5 * C₂) := by
    linarith only [hs_out, show R_loc / (5 * C₂) = (2 / 5 : ℝ) * (R_loc / (2 * C₂)) by ring]
  have hdiv : R_loc' / (4 * C₂) + (D + s) ≤ R_loc / (4 * C₂) := by
    have h4 : (0 : ℝ) < 4 * C₂ := by positivity
    rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ h4]
    linarith only [hR_nest]
  have hRout_lt : B'.base.R_out < R_loc' / (4 * C₂) := by linarith only [B'.base.R_out_mem.2, hs'_pos]
  have hR2_eq : R_loc' / (2 * C₂) = 2 * (R_loc' / (4 * C₂)) := by ring
  have hR5_eq : R_loc / (5 * C₂) = (4 / 5 : ℝ) * (R_loc / (4 * C₂)) := by ring
  constructor
  · rcases hbig with h78 | hsub
    · linarith only [h78, hRout_lt, hdiv, hR5_eq, hs_pos, hD_pos]
    · by_cases h78' : (7 / 8 : ℝ) * D ≤ B'.base.R_out
      · linarith only [h78', hRout_lt, hdiv, hR5_eq, hs_pos, hD_pos]
      · push Not at h78'
        have hD_lt : D < (44 / 5 : ℝ) * s := by linarith only [hsub, h78']
        linarith only [hD_lt, hR5_gt, hs_pos]
  · rcases hbig with h78 | hsub
    · linarith only [h78, hRout_lt, hR2_eq, hD_pos]
    · linarith only [hsub, hfar, hRout_lt, hR2_eq, hs_pos, hD_pos]

/-! ## 3. Ruling out `(3 / 4) * D < Y y' 2 - Y y 2` in Far Big-Overlap -/

/-- In Far Big-Overlap (`4 * s < D`, `32 * s' ≤ D`, `(3/2) * D < R_loc / (5 C₂)`,
`(144/100) * D < R_loc' / (2 C₂)`), rules out `(3 / 4) * D < Y y' 2 - Y y 2` in one shot:
the point `q_mid = g'.Ψ (log ((35/100) * D) + θ_e I)` lies in `ℬ̄_{D/2}(y') ⊆ B.oh.SigmaMinus`,
satisfies `dist (Y q_mid) (Y y) > D > 4 * s` and `Y q_mid 2 > Y y 2 + 0.69 D`,
directly contradicting `B.oh.below_graph` against `g.Ψ` (whose height is `< Y y 2 + 0.45 D`). -/
theorem thinSlab_nested_far_not_above
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y y' : M} {s s' R_loc R_loc' : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hp' : ThinSlabPairIII11 d C₁ 8 y' s')
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hscale' : 8 * C₂ * thinSlabPropII13C0 * s' < R_loc')
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    (hβ' : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc')
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {g' : ThinSlabPairGraph d y' s' R_loc' N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g) (B' : ThinSlabRegionsBundle d g')
    (hy'_sm : y' ∈ B.oh.SigmaMinus)
    (hfar : 4 * s < dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (h32 : 32 * s' ≤ dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)))
    (hD32_lt : dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) * 3 / 2 < R_loc / (5 * C₂))
    (hR2'_gt : (144 / 100 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < R_loc' / (2 * C₂))
    (hdz_gt : (7 / 10 : ℝ) * dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y)) < Y y' 2 - Y y 2) :
    False := by
  have hs_pos : 0 < s := hp.s_pos
  have hs'_pos : 0 < s' := hp'.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_milli : ε ≤ 1 / 1000 := by linarith only [hε_le]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set D : ℝ := dist (coordinateToEuclidean (Y y')) (coordinateToEuclidean (Y y))
  have hD_pos : 0 < D := by linarith only [hfar, hs_pos]
  set y₁' : ℂ := spatialGraphProjection 0 1 (Y y)
  set y₂' : ℂ := spatialGraphProjection 0 1 (Y y')
  set d₀ : ℝ := ‖y₂' - y₁'‖
  have hd₀_nn : 0 ≤ d₀ := norm_nonneg _
  have hD_sq : D ^ 2 = d₀ ^ 2 + (Y y' 2 - Y y 2) ^ 2 := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq
  have hd₀_le : d₀ ≤ (72 / 100 : ℝ) * D := by
    nlinarith only [hD_sq, hdz_gt, hd₀_nn, hD_pos]
  have hdz_le : Y y' 2 - Y y 2 ≤ D := by
    nlinarith only [hD_sq, sq_nonneg d₀, hdz_gt, hD_pos]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs'_out : 100 * s' < R_loc' / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s' ≤ 8 * C₂ * thinSlabPropII13C0 * s' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs'_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale', hC₂_pos, hs'_pos]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR'_pos : 0 < R_loc' := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs'_out; nlinarith only [h, hs'_pos, hC₂_pos]
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  have htilt_g' : Real.sqrt ((g'.T ![0, 0, 1] 0) ^ 2 + (g'.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp' hN hε_pos hε_le hC₂ hscale' hβ' g'
  have hy'_not_Ehat : y' ∉ B.oh.Ehat :=
    thinSlab_nested_y'_not_Ehat hp hp' hN hε_pos hε_milli hNε hC₁ hC₂ hscale B
      (Or.inl ⟨hfar, h32, by linarith only [hD32_lt, hD_pos]⟩)
  have hball_sm : thinSlabIntrinsicClosedBall d y' (D / 2) ⊆ B.oh.SigmaMinus :=
    B.oh.intrinsic_ball_in_SigmaMinus y' hy'_sm hy'_not_Ehat hfar hD32_lt
  -- Choose outward horizontal unit direction `e_out`.
  set e_out : ℂ := if h0 : y₂' - y₁' = 0 then 1 else (y₂' - y₁') / (d₀ : ℂ)
  have he_out : ‖e_out‖ = 1 := by
    dsimp only [e_out]
    split_ifs with h0
    · exact norm_one
    · have hd0_pos : 0 < d₀ := norm_pos_iff.mpr h0
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd0_pos.le, div_self hd0_pos.ne']
  have hy₂₁_e : (y₂' - y₁') * e_out⁻¹ = (d₀ : ℂ) := by
    dsimp only [e_out]
    split_ifs with h0
    · simp [d₀, h0]
    · have hd0_pos : 0 < d₀ := norm_pos_iff.mpr h0
      have hd0_ne : (d₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0_pos.ne'
      field_simp [h0, hd0_ne]
  -- Map `e_out` into `g'.T`'s frame.
  set v_T : Fin 3 → ℝ := g'.T ![e_out.re, e_out.im, 0]
  set u_T : ℂ := ⟨v_T 0, v_T 1⟩
  have he2 : e_out.re ^ 2 + e_out.im ^ 2 = 1 := by
    have h := Complex.sq_norm e_out; rw [he_out, one_pow, Complex.normSq_apply] at h; linarith only [h]
  have hvT_unit : v_T 0 ^ 2 + v_T 1 ^ 2 + v_T 2 ^ 2 = 1 := by
    have h1 := g'.mg.orthogonal ![e_out.re, e_out.im, 0] ![e_out.re, e_out.im, 0]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at h1
    change v_T 0 * v_T 0 + v_T 1 * v_T 1 + v_T 2 * v_T 2 = e_out.re * e_out.re + e_out.im * e_out.im at h1
    nlinarith only [h1, he2]
  have hvT2_bd : |v_T 2| ≤ 1 / 2000 := by
    set a_inv := g'.T.symm ![0, 0, 1]
    have hainv2 : a_inv 2 = (g'.T ![0, 0, 1]) 2 := by
      have h1 := orthogonal_symm_dot_right g'.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, mul_zero,
        mul_one, zero_add] at h1
      exact h1
    have hainv_unit : a_inv 0 ^ 2 + a_inv 1 ^ 2 + a_inv 2 ^ 2 = 1 := by
      have h1 := orthogonal_symm g'.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      change a_inv 0 * a_inv 0 + a_inv 1 * a_inv 1 + a_inv 2 * a_inv 2 = 1 at h1
      nlinarith only [h1]
    have ha_unit : (g'.T ![0, 0, 1]) 0 ^ 2 + (g'.T ![0, 0, 1]) 1 ^ 2 + (g'.T ![0, 0, 1]) 2 ^ 2 = 1 := by
      have h1 := g'.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
      nlinarith only [h1]
    have hsin_sq : a_inv 0 ^ 2 + a_inv 1 ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt_g' 2
      rw [Real.sq_sqrt (by positivity)] at h
      rw [hainv2] at hainv_unit; linarith only [hainv_unit, ha_unit, h]
    have hvT2_eq : v_T 2 = e_out.re * a_inv 0 + e_out.im * a_inv 1 := by
      have hdot : v_T ⬝ᵥ ![0, 0, 1] = ![e_out.re, e_out.im, 0] ⬝ᵥ a_inv := by
        have h2 := g'.mg.orthogonal ![e_out.re, e_out.im, 0] a_inv
        simp only [a_inv, ContinuousLinearEquiv.apply_symm_apply] at h2
        exact h2
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, mul_one,
        zero_add, add_zero] at hdot
      exact hdot
    have hcs : v_T 2 ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by
      rw [hvT2_eq]
      have h1 : (e_out.re * a_inv 0 + e_out.im * a_inv 1) ^ 2 ≤
          (e_out.re ^ 2 + e_out.im ^ 2) * (a_inv 0 ^ 2 + a_inv 1 ^ 2) := by
        nlinarith only [sq_nonneg (e_out.re * a_inv 1 - e_out.im * a_inv 0)]
      rw [he2, one_mul] at h1; exact h1.trans hsin_sq
    exact abs_le_of_sq_le_sq hcs (by positivity)
  have huT_ge : 999 / 1000 ≤ ‖u_T‖ := by
    have h1 : ‖u_T‖ ^ 2 = v_T 0 ^ 2 + v_T 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [u_T]; ring
    have hv2sq : v_T 2 ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvT2_bd 2
    nlinarith only [h1, hvT_unit, hv2sq, norm_nonneg u_T]
  have huT_pos : 0 < ‖u_T‖ := by linarith only [huT_ge]
  set e_T : ℂ := u_T / (‖u_T‖ : ℂ)
  have heT_norm : ‖e_T‖ = 1 := by
    dsimp only [e_T]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg huT_pos.le, div_self huT_pos.ne']
  obtain ⟨θ₀, hθ₀1, hθ₀2, hdist₀⟩ := g'.near_center
  have hθe_ex : ∃ θ_e : ℝ, g'.α < θ_e ∧ θ_e < g'.α + 2 * Real.pi * (N : ℝ) ∧
      |θ_e - θ₀| ≤ 2 * Real.pi ∧ exp ((θ_e : ℂ) * I) = e_T := by
    by_cases hlow : θ₀ ≤ g'.α + 2 * Real.pi
    · obtain ⟨θ_e, h1, h2, h3⟩ := thin_slab_exists_angle_in_band θ₀ heT_norm
      exact ⟨θ_e, by linarith only [hθ₀1, h1],
        by nlinarith only [h2, hlow, hN24, Real.pi_pos],
        by rw [abs_le]; constructor <;> linarith only [h1, h2, Real.pi_pos], h3⟩
    · push Not at hlow
      obtain ⟨θ_e, h1, h2, h3⟩ := thin_slab_exists_angle_in_band (θ₀ - 2 * Real.pi) heT_norm
      exact ⟨θ_e, by linarith only [hlow, h1], by linarith only [h2, hθ₀2],
        by rw [abs_le]; constructor <;> linarith only [h1, h2, Real.pi_pos], h3⟩
  obtain ⟨θ_e, hθe1, hθe2, hθe_close, hθe_exp⟩ := hθe_ex
  set r_mid : ℝ := (35 / 100 : ℝ) * D
  have hrmid_pos : 0 < r_mid := by dsimp [r_mid]; positivity
  have hs'3_le_mid : s' / 3 ≤ r_mid := by dsimp [r_mid]; linarith only [h32, hs'_pos]
  have hrmid_lt : r_mid < R_loc' / (2 * C₂) := by dsimp [r_mid]; linarith only [hR2'_gt, hD_pos]
  -- Step inward `s' → s'/3`, angularly `θ₀ → θ_e` at `s'/3`, outward `s'/3 → r_mid`: length < `D / 2`.
  set w_mid : ℂ := (Real.log r_mid : ℂ) + (θ_e : ℂ) * I
  set q_mid : M := g'.Ψ w_mid
  have hw_mid_mem : w_mid ∈ almostFlatLogRegion (s' / 4) (R_loc' / (2 * C₂)) g'.α N :=
    ⟨by simp [w_mid]; exact Real.log_lt_log (by positivity) (by linarith only [hs'3_le_mid, hs'_pos]),
     by simp [w_mid]; exact Real.log_lt_log hrmid_pos hrmid_lt,
     by simpa [w_mid] using hθe1, by simpa [w_mid] using hθe2⟩
  have hqmid_sm : q_mid ∈ B.oh.SigmaMinus := by
    apply hball_sm
    show thinSlabIntrinsicEDist d y' q_mid ≤ ENNReal.ofReal (D / 2)
    have hstep_in := thinSlab_graph_intrinsicEDist_radial_le g' hs'_pos hε_pos.le hε_milli
      (by linarith only [hs'_pos] : s' / 4 < s' / 3) (by linarith only [hs'_pos] : s' / 3 ≤ s')
      (by linarith only [hs'_out, hs'_pos]) hθ₀1 hθ₀2
    have hstep_in' : thinSlabIntrinsicEDist d (g'.Ψ ((Real.log s' : ℂ) + (θ₀ : ℂ) * I))
        (g'.Ψ ((Real.log (s' / 3) : ℂ) + (θ₀ : ℂ) * I)) ≤ ENNReal.ofReal ((101 / 100 : ℝ) * (s' - s' / 3)) := by
      rw [thinSlabIntrinsicEDist_comm]; exact hstep_in
    have hstep_ang := thinSlab_graph_intrinsicEDist_angular_le g' hs'_pos hε_pos.le hε_milli (ρ := s' / 3)
      (by linarith only [hs'_pos]) (by linarith only [hs'_out, hs'_pos]) hθ₀1 hθ₀2 hθe1 hθe2
    have hstep_out := thinSlab_graph_intrinsicEDist_radial_le g' hs'_pos hε_pos.le hε_milli
      (by linarith only [hs'_pos] : s' / 4 < s' / 3) hs'3_le_mid hrmid_lt hθe1 hθe2
    have ht1 := thinSlabIntrinsicEDist_triangle d y'
      (g'.Ψ ((Real.log s' : ℂ) + (θ₀ : ℂ) * I)) (g'.Ψ ((Real.log (s' / 3) : ℂ) + (θ₀ : ℂ) * I))
    have ht2 := thinSlabIntrinsicEDist_triangle d y'
      (g'.Ψ ((Real.log (s' / 3) : ℂ) + (θ₀ : ℂ) * I)) (g'.Ψ ((Real.log (s' / 3) : ℂ) + (θ_e : ℂ) * I))
    have ht3 := thinSlabIntrinsicEDist_triangle d y'
      (g'.Ψ ((Real.log (s' / 3) : ℂ) + (θ_e : ℂ) * I)) q_mid
    have htot : thinSlabIntrinsicEDist d y' q_mid ≤
        ENNReal.ofReal (2 * s' + (101 / 100 : ℝ) * (s' - s' / 3) +
          (101 / 100 : ℝ) * (s' / 3) * |θ_e - θ₀| + (101 / 100 : ℝ) * (r_mid - s' / 3)) := by
      rw [ENNReal.ofReal_add (by nlinarith only [hs'_pos, abs_nonneg (θ_e - θ₀)]) (by linarith only [hs'3_le_mid]),
        ENNReal.ofReal_add (by linarith only [hs'_pos]) (by positivity),
        ENNReal.ofReal_add (by positivity) (by linarith only [hs'_pos])]
      exact ht3.trans (add_le_add (ht2.trans (add_le_add (ht1.trans (add_le_add hdist₀ hstep_in')) hstep_ang)) hstep_out)
    refine htot.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hang_le : (101 / 100 : ℝ) * (s' / 3) * |θ_e - θ₀| ≤ (101 / 100 : ℝ) * (s' / 3) * (630 / 100) :=
      mul_le_mul_of_nonneg_left (hθe_close.trans (by linarith only [hpi])) (by positivity)
    dsimp only [r_mid]; linarith only [hang_le, h32, hs'_pos, hD_pos]
  -- Height and horizontal projection bounds at `q_mid`.
  have htight' := thinSlab_doubleSpiral_tight_height hp' hε_pos hε_milli hN hC₂ hscale' B'.ds
  have hgu'_bd : |g'.u w_mid| ≤ (56 / 1000 : ℝ) * D := by
    have h1 := htight'.1 r_mid ⟨by dsimp [r_mid]; linarith only [h32, hs'_pos], hrmid_lt⟩ θ_e
      ⟨by linarith only [hθe1, Real.pi_pos], by linarith only [hθe2, Real.pi_pos]⟩
    have hu_eq : |g'.u w_mid| = |B'.ds.u_norm w_mid| := by
      rcases B'.ds.choice with ⟨_, _, hu⟩ | ⟨_, _, hu⟩
      · rw [hu]
      · rw [hu]; dsimp only; rw [abs_neg]
    rw [hu_eq]
    have habs : |r_mid - s'| ≤ r_mid := abs_le.mpr ⟨by dsimp [r_mid]; linarith only [h32, hs'_pos], by linarith only [hs'_pos]⟩
    dsimp only [w_mid, r_mid] at h1 habs ⊢
    linarith only [h1, habs, h32, hs'_pos, hD_pos]
  have hv_dev : |Y q_mid 2 - Y y' 2| ≤ (57 / 1000 : ℝ) * D := by
    have hv := g'.vertical_coord_dev_le (htilt_g'.trans (by norm_num)) hw_mid_mem
    have hre : Real.exp w_mid.re = r_mid := by simp [w_mid, Real.exp_log hrmid_pos]
    rw [hre] at hv
    dsimp only [q_mid, r_mid] at hv ⊢
    linarith only [hv, hgu'_bd, hD_pos]
  have hY_mid_gt : (64 / 100 : ℝ) * D < Y q_mid 2 - Y y 2 := by
    linarith only [hdz_gt, (abs_le.mp hv_dev).1, hD_pos]
  have hdot_horiz : ((spatialGraphProjection 0 1 (Y q_mid) - y₂') * e_out⁻¹).re =
      (Y q_mid - Y y') ⬝ᵥ ![e_out.re, e_out.im, 0] := by
    have heinv : e_out⁻¹ = starRingEnd ℂ e_out := by
      have hmul : e_out * starRingEnd ℂ e_out = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he_out]; norm_num
      exact inv_eq_of_mul_eq_one_right hmul
    rw [heinv, mul_re, Complex.conj_re, Complex.conj_im, sub_re, sub_im]
    simp [dotProduct, Fin.sum_univ_three, y₂', spatialGraphProjection]
  have hdot_T : (Y q_mid - Y y') ⬝ᵥ ![e_out.re, e_out.im, 0] = r_mid * ‖u_T‖ + g'.u w_mid * v_T 2 := by
    have h1 := (g'.mg.orthogonal (Y q_mid - Y y') ![e_out.re, e_out.im, 0]).symm
    rw [g'.mg.graph w_mid hw_mid_mem] at h1
    have hexp_w : exp w_mid = (r_mid : ℂ) * e_T := by
      dsimp only [w_mid]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hrmid_pos, hθe_exp]
    have hre_eT : (exp w_mid).re * v_T 0 + (exp w_mid).im * v_T 1 = r_mid * ‖u_T‖ := by
      rw [hexp_w]
      have hu_eq : e_T.re * v_T 0 + e_T.im * v_T 1 = ‖u_T‖ := by
        have h1 : e_T.re = v_T 0 / ‖u_T‖ := by simp [e_T, u_T, Complex.div_ofReal_re]
        have h2 : e_T.im = v_T 1 / ‖u_T‖ := by simp [e_T, u_T, Complex.div_ofReal_im]
        have h3 : ‖u_T‖ ^ 2 = v_T 0 ^ 2 + v_T 1 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [u_T]; ring
        rw [h1, h2]; field_simp [huT_pos.ne']; linarith only [h3]
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
      linarith only [show r_mid * e_T.re * v_T 0 + r_mid * e_T.im * v_T 1 = r_mid * (e_T.re * v_T 0 + e_T.im * v_T 1) by ring,
        congrArg (r_mid * ·) hu_eq]
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 ⊢
    change _ = (exp w_mid).re * v_T 0 + (exp w_mid).im * v_T 1 + g'.u w_mid * v_T 2 at h1
    rw [hre_eT] at h1; exact h1
  set p_mid : ℂ := spatialGraphProjection 0 1 (Y q_mid)
  have hhoriz_ge : d₀ + (349 / 1000 : ℝ) * D ≤ ‖p_mid - y₁'‖ := by
    have hsplit : (p_mid - y₁') * e_out⁻¹ = (d₀ : ℂ) + (p_mid - y₂') * e_out⁻¹ := by
      rw [show p_mid - y₁' = (y₂' - y₁') + (p_mid - y₂') by ring, add_mul, hy₂₁_e]
    have hre_ge : d₀ + (349 / 1000 : ℝ) * D ≤ ((p_mid - y₁') * e_out⁻¹).re := by
      rw [hsplit, add_re, ofReal_re, hdot_horiz, hdot_T]
      have hprod : |g'.u w_mid * v_T 2| ≤ (56 / 2000000 : ℝ) * D := by
        rw [abs_mul]; nlinarith only [hgu'_bd, hvT2_bd, abs_nonneg (g'.u w_mid), abs_nonneg (v_T 2), hD_pos]
      have h1 : (999 / 1000 : ℝ) * r_mid ≤ r_mid * ‖u_T‖ := by nlinarith only [huT_ge, hrmid_pos]
      dsimp only [r_mid] at h1 ⊢; linarith only [h1, (abs_le.mp hprod).1, hD_pos]
    have hnorm_eq : ‖p_mid - y₁'‖ = ‖(p_mid - y₁') * e_out⁻¹‖ := by
      rw [norm_mul, norm_inv, he_out, inv_one, mul_one]
    rw [hnorm_eq]; exact hre_ge.trans (Complex.re_le_norm _)
  have hhoriz_le : ‖p_mid - y₁'‖ ≤ (110 / 100 : ℝ) * D := by
    have hdist_q' : dist (coordinateToEuclidean (Y q_mid)) (coordinateToEuclidean (Y y')) ≤ (36 / 100 : ℝ) * D := by
      have hsq := g'.dist_sq_eq hw_mid_mem
      have hre : Real.exp w_mid.re = r_mid := by simp [w_mid, Real.exp_log hrmid_pos]
      rw [hre] at hsq
      have hgu_sq : g'.u w_mid ^ 2 ≤ ((56 / 1000 : ℝ) * D) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgu'_bd 2
      dsimp only [q_mid, r_mid] at hsq ⊢
      nlinarith only [hsq, hgu_sq, dist_nonneg (x := coordinateToEuclidean (Y (g'.Ψ w_mid))) (y := coordinateToEuclidean (Y y')), hD_pos]
    have hsub_le : ‖p_mid - y₂'‖ ≤ (36 / 100 : ℝ) * D :=
      (norm_spatialGraphProjection_sub_le_dist (Y q_mid) (Y y')).trans hdist_q'
    have htri := norm_add_le (p_mid - y₂') (y₂' - y₁')
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hsub_le, hd₀_le, hD_pos]
  have hdist_mid_gt : 4 * s < dist (coordinateToEuclidean (Y q_mid)) (coordinateToEuclidean (Y y)) := by
    have hsq := thinSlab_dist_sq_eq_horiz_sq_add_vert_sq (P := Y q_mid) (Q := Y y)
    have h1 : (d₀ + (349 / 1000 : ℝ) * D) ^ 2 ≤ ‖p_mid - y₁'‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hd₀_nn, hD_pos]) hhoriz_ge 2
    have h2 : ((Y y' 2 - Y y 2) - (57 / 1000 : ℝ) * D) ^ 2 ≤ (Y q_mid 2 - Y y 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hdz_gt, hD_pos]) (by linarith only [(abs_le.mp hv_dev).1]) 2
    have hgt_D : D ^ 2 < dist (coordinateToEuclidean (Y q_mid)) (coordinateToEuclidean (Y y)) ^ 2 := by
      nlinarith only [hsq, h1, h2, hD_sq, hd₀_nn, hdz_le, hD_pos]
    have hgt_D' : D < dist (coordinateToEuclidean (Y q_mid)) (coordinateToEuclidean (Y y)) := by
      nlinarith only [hgt_D, hD_pos, dist_nonneg (x := coordinateToEuclidean (Y q_mid)) (y := coordinateToEuclidean (Y y))]
    linarith only [hgt_D', hfar]
  -- Regraph `g` tightly on `(s / 2, R_loc / (2 C₂))` to find `w₁ ∈ almostFlatLogRegion (s/4) (R_loc/(2 C₂)) (g.α + 4π) (N - 4)` above `p_mid`.
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale B.ds
  have hsub_half : almostFlatLogRegion (s / 2) (R_loc / (2 * C₂)) g.α N ⊆
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun w hw =>
    ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  let mg_half : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) g.T g.Ψ g.u
      (s / 2) (R_loc / (2 * C₂)) g.α N ε :=
    { orthogonal := g.mg.orthogonal
      continuous := g.mg.continuous.mono hsub_half
      graph := fun w hw => g.mg.graph w (hsub_half hw)
      smooth := fun w hw => g.mg.smooth w (hsub_half hw)
      minimal := fun w hw => g.mg.minimal w (hsub_half hw)
      gradient := fun w hw => g.mg.gradient w (hsub_half hw)
      curvature := fun w hw => g.mg.curvature w (hsub_half hw) }
  have hheight_g : ∀ w ∈ almostFlatLogRegion (s / 2) (R_loc / (2 * C₂)) g.α N, |g.u w| ≤ 4 * Real.exp w.re := by
    intro w hw
    have hρ_lo2 : s / 2 < Real.exp w.re := by
      calc s / 2 = Real.exp (Real.log (s / 2)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp w.re := Real.exp_lt_exp.mpr hw.1
    have hρ_hi2 : Real.exp w.re < R_loc / (2 * C₂) := by
      calc Real.exp w.re < Real.exp (Real.log (R_loc / (2 * C₂))) := Real.exp_lt_exp.mpr hw.2.1
        _ = R_loc / (2 * C₂) := Real.exp_log (by linarith only [hs_out, hs_pos])
    have h1 := htight.1 (Real.exp w.re) ⟨by linarith only [hρ_lo2, hs_pos], hρ_hi2⟩ w.im ⟨hw.2.2.1, hw.2.2.2⟩
    rw [Real.log_exp, Complex.re_add_im] at h1
    have hu_eq : |g.u w| = |B.ds.u_norm w| := by
      rcases B.ds.choice with ⟨_, _, hu⟩ | ⟨_, _, hu⟩
      · rw [hu]
      · rw [hu]; dsimp only; rw [abs_neg]
    rw [hu_eq]
    have habs : |Real.exp w.re - s| ≤ Real.exp w.re + s :=
      abs_le.mpr ⟨by linarith only [Real.exp_pos w.re, hs_pos], by linarith only [Real.exp_pos w.re, hs_pos]⟩
    linarith only [h1, habs, hρ_lo2, hs_pos]
  obtain ⟨th₁⟩ := thinSlab_regraph_horizontal_tight mg_half hε_pos.le hε_milli (η := 1 / 2000)
    (by norm_num) (by norm_num) htilt_g (by positivity)
    (by linarith only [hs_out, hs_pos]) (by omega) hheight_g
  have hp_pos : 0 < ‖p_mid - y₁'‖ := by linarith only [hhoriz_ge, hd₀_nn, hD_pos]
  have hp_lo : (25 / 24 : ℝ) * (s / 2) < ‖p_mid - y₁'‖ := by linarith only [hhoriz_ge, hd₀_nn, hfar, hs_pos]
  have hp_hi : ‖p_mid - y₁'‖ < (24 / 25 : ℝ) * (R_loc / (2 * C₂)) := by
    have hR5_R2 : R_loc / (5 * C₂) = (2 / 5 : ℝ) * (R_loc / (2 * C₂)) := by ring
    linarith only [hhoriz_le, hD32_lt, hR5_R2, hD_pos]
  set e_p : ℂ := (p_mid - y₁') / (‖p_mid - y₁'‖ : ℂ)
  have hep_norm : ‖e_p‖ = 1 := by
    dsimp only [e_p]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp_pos.le, div_self hp_pos.ne']
  obtain ⟨φ₁, hφ₁_lo, hφ₁_hi, hφ₁_exp⟩ := thin_slab_exists_angle_in_band (th₁.α_lo + 6 * Real.pi) hep_norm
  set ξ₁ : ℂ := (Real.log ‖p_mid - y₁'‖ : ℂ) + (φ₁ : ℂ) * I
  have hξ₁_mem : ξ₁ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * (s / 2)) < ξ.re ∧
      ξ.re < Real.log ((24 / 25 : ℝ) * (R_loc / (2 * C₂))) ∧ th₁.α_lo < ξ.im ∧ ξ.im < th₁.α_hi} := by
    refine ⟨by simp [ξ₁]; exact Real.log_lt_log (by positivity) hp_lo,
      by simp [ξ₁]; exact Real.log_lt_log hp_pos hp_hi,
      by simp [ξ₁]; linarith only [hφ₁_lo, Real.pi_pos],
      by simp [ξ₁]; nlinarith only [hφ₁_hi, th₁.span_eq, hN24, Real.pi_pos, Real.pi_gt_three]⟩
  have hw₁_inner4 : th₁.w_map ξ₁ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) := by
    have h1 := th₁.w_map_inner4 ξ₁ hξ₁_mem (by simp [ξ₁]; linarith only [hφ₁_lo, Real.pi_pos])
      (by simp [ξ₁]; nlinarith only [hφ₁_hi, th₁.span_eq, hN24, Real.pi_pos, Real.pi_gt_three])
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩
  have hproj_eq : spatialGraphProjection 0 1 (Y q_mid) = spatialGraphProjection 0 1 (Y (g.Ψ (th₁.w_map ξ₁))) := by
    have hgr := th₁.graph_h ξ₁ hξ₁_mem
    have hexp_ξ₁ : exp ξ₁ = p_mid - y₁' := by
      dsimp only [ξ₁]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hp_pos, hφ₁_exp]
      dsimp only [e_p]; field_simp [Complex.ofReal_ne_zero.mpr hp_pos.ne']
    have h1 := congrArg (spatialGraphProjection 0 1) hgr
    have h2 : spatialGraphProjection 0 1 (Y (g.Ψ (th₁.w_map ξ₁)) - Y y) =
        spatialGraphProjection 0 1 (Y (g.Ψ (th₁.w_map ξ₁))) - y₁' := by
      apply Complex.ext <;> simp [spatialGraphProjection, y₁']
    have h3 : spatialGraphProjection 0 1 (logarithmicGraph th₁.u_h ξ₁) = p_mid - y₁' := by
      rw [← hexp_ξ₁]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    rw [h2, h3] at h1
    dsimp only [p_mid] at h1 ⊢; exact (sub_left_inj.mp h1).symm
  have hbelow := B.oh.below_graph (htilt_g.trans (by norm_num)) q_mid hqmid_sm hdist_mid_gt
    (th₁.w_map ξ₁) hw₁_inner4 hproj_eq
  -- Bound `Y (g.Ψ (th₁.w_map ξ₁)) 2 - Y y 2 < 0.45 * D`.
  have hw₁_full : th₁.w_map ξ₁ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    hsub_half (th₁.mapsTo_w hξ₁_mem)
  have hρ₁_le : Real.exp (th₁.w_map ξ₁).re ≤ (120 / 100 : ℝ) * D := by
    have hrc := (abs_le.mp (th₁.re_close ξ₁ hξ₁_mem)).2
    have hre_ξ : ξ₁.re = Real.log ‖p_mid - y₁'‖ := by simp [ξ₁]
    have hexp_100 : Real.exp (1 / 100 : ℝ) ≤ 102 / 100 := by
      have h1 : 1 - (1 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
      rw [Real.exp_neg] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 100 : ℝ)).le
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h2; linarith only [h2]
    calc Real.exp (th₁.w_map ξ₁).re ≤ Real.exp (ξ₁.re + 1 / 100) := Real.exp_le_exp.mpr (by linarith only [hrc])
      _ = ‖p_mid - y₁'‖ * Real.exp (1 / 100 : ℝ) := by rw [Real.exp_add, hre_ξ, Real.exp_log hp_pos]
      _ ≤ ((110 / 100 : ℝ) * D) * (102 / 100 : ℝ) :=
          mul_le_mul hhoriz_le hexp_100 (Real.exp_pos _).le (by positivity)
      _ ≤ (120 / 100 : ℝ) * D := by nlinarith only [hD_pos]
  have hgu_bd : |g.u (th₁.w_map ξ₁)| ≤ (45 / 100 : ℝ) * D := by
    have hρ_lo1 : s / 4 < Real.exp (th₁.w_map ξ₁).re := by
      calc s / 4 = Real.exp (Real.log (s / 4)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (th₁.w_map ξ₁).re := Real.exp_lt_exp.mpr hw₁_full.1
    have hρ_hi1 : Real.exp (th₁.w_map ξ₁).re < R_loc / (2 * C₂) := by
      calc Real.exp (th₁.w_map ξ₁).re < Real.exp (Real.log (R_loc / (2 * C₂))) := Real.exp_lt_exp.mpr hw₁_full.2.1
        _ = R_loc / (2 * C₂) := Real.exp_log (by linarith only [hs_out, hs_pos])
    have h1 := htight.1 (Real.exp (th₁.w_map ξ₁).re) ⟨hρ_lo1, hρ_hi1⟩ (th₁.w_map ξ₁).im ⟨hw₁_full.2.2.1, hw₁_full.2.2.2⟩
    rw [Real.log_exp, Complex.re_add_im] at h1
    have hu_eq : |g.u (th₁.w_map ξ₁)| = |B.ds.u_norm (th₁.w_map ξ₁)| := by
      rcases B.ds.choice with ⟨_, _, hu⟩ | ⟨_, _, hu⟩
      · rw [hu]
      · rw [hu]; dsimp only; rw [abs_neg]
    rw [hu_eq]
    have habs : |Real.exp (th₁.w_map ξ₁).re - s| ≤ Real.exp (th₁.w_map ξ₁).re + s :=
      abs_le.mpr ⟨by linarith only [Real.exp_pos (th₁.w_map ξ₁).re, hs_pos], by linarith only [Real.exp_pos (th₁.w_map ξ₁).re, hs_pos]⟩
    linarith only [h1, habs, hρ₁_le, hfar, hs_pos, hD_pos]
  have hY_g_le : Y (g.Ψ (th₁.w_map ξ₁)) 2 - Y y 2 ≤ (46 / 100 : ℝ) * D := by
    have hv := g.vertical_coord_dev_le (htilt_g.trans (by norm_num)) hw₁_full
    linarith only [(abs_le.mp hv).2, hgu_bd, hρ₁_le, hD_pos]
  linarith only [hbelow, hY_mid_gt, hY_g_le, hD_pos]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_graph_intrinsicEDist_angular_le
#print axioms TwoAxisHelicoid.thinSlab_graph_intrinsicEDist_radial_le
#print axioms TwoAxisHelicoid.thinSlab_nested_y'_not_Ehat
#print axioms TwoAxisHelicoid.thinSlab_nested_closure_D'_sub_D
#print axioms TwoAxisHelicoid.thinSlab_nested_vertical_gap_le
#print axioms TwoAxisHelicoid.thinSlab_nested_far_bigOverlap_bounds
#print axioms TwoAxisHelicoid.thinSlab_nested_far_not_above
