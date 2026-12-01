import TwoAxisHelicoid.CM1CircleNormalCurve
import TwoAxisHelicoid.ImmersedMinimalParametrization
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# CM I Spacer-Route: Unit-Speed Circle `AlmostFlatNormalCurve` on a Horizontal Multigraph

Constructs an explicit `AlmostFlatNormalCurve g ν` along a horizontal circle `r = ρ_γ` of any
horizontal `AlmostFlatMultigraph` `(Ψ, u)` inside a regular isometric minimal surface `(M, g, Y)`
(such as `barrierRegularLocus Q` with `barrierRegularMetric hQ`), using `cm1_racetrack_in_rectangle`,
arc-length reparametrization via `Homeomorph.contDiff_symm_deriv`, and Gram-Schmidt outward normal
in log-polar coordinates:

* `cm1_circle_arclength_normal_curve`: given `r₂ < ρ_γ / 2`, `2 * ρ_γ < R₂`, `α < θ₀`,
  `θ₀ + T < α + 2 * π * N`, and slope `0 ≤ τ ≤ 1 / 1000`, constructs `ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M`
  such that:
  1. `AlmostFlatNormalCurve g ν`;
  2. `∀ s, (ν s).proj ∈ Ψ '' almostFlatLogRegion (ρ_γ / 2) (2 * ρ_γ) α N`;
  3. `∀ s ∈ Icc 0 (ρ_γ * T), ∃ θ ∈ Icc θ₀ (θ₀ + T), (ν s).proj = Ψ ((Real.log ρ_γ : ℂ) + (θ : ℂ) * I)`;
  4. `∀ s ∈ Icc 0 (ρ_γ * T), 1 / (2 * ρ_γ) ≤ almostFlatGeodesicCurvature Y ν s ∧
       almostFlatGeodesicCurvature Y ν s ≤ 2 / ρ_γ`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle intervalIntegral
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff Manifold RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## Helper: `ContMDiffAt` of `Ψ` from regularity of `Y` -/

private lemma cm1_multigraph_param_contMDiffAt {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {Ψ : ℂ → M} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u ρ₁ ρ₂ α N ε)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Ψ w := by
  have hopen : IsOpen (almostFlatLogRegion ρ₁ ρ₂ α N) := isOpen_almostFlatLogRegion ρ₁ ρ₂ α N
  have hcont : ContinuousAt Ψ w := mg.continuous.continuousAt (hopen.mem_nhds hw)
  have heq : Y ∘ Ψ =ᶠ[𝓝 w] logarithmicGraph u := by
    filter_upwards [hopen.mem_nhds hw] with z hz
    exact mg.graph z hz
  have hsm : ContDiffAt ℝ ∞ (Y ∘ Ψ) w :=
    (logarithmicGraph_contDiffAt (mg.smooth w hw)).congr_of_eventuallyEq heq
  have hchart : ContDiffAt ℝ ∞ (chartAt ℂ (Ψ w) ∘ Ψ) w :=
    continuous_surface_parameter_chart_smooth (regular (Ψ w)) (mem_chart_source ℂ (Ψ w)) hcont hsm
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe] using hchart.contDiffWithinAt

/-! ## Helper: smooth 1D arc-length inverse -/

private lemma cm1_arclength_inverse {v : ℝ → ℝ} {c_min : ℝ} (hc : 0 < c_min)
    (hv_sm : ContDiff ℝ ∞ v) (hv_ge : ∀ t, c_min ≤ v t) :
    ∃ (L τ : ℝ → ℝ),
      ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ τ ∧
      L 0 = 0 ∧ τ 0 = 0 ∧
      (∀ t, HasDerivAt L (v t) t) ∧
      (∀ s, L (τ s) = s) ∧ (∀ t, τ (L t) = t) ∧
      StrictMono L ∧ StrictMono τ ∧
      (∀ s, HasDerivAt τ (v (τ s))⁻¹ s) := by
  let L : ℝ → ℝ := fun t => ∫ ξ in (0 : ℝ)..t, v ξ
  have hL_deriv : ∀ t, HasDerivAt L (v t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hv_sm.continuous.intervalIntegrable 0 t)
      (hv_sm.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hv_sm.continuous.continuousAt
  have hL_sm : ContDiff ℝ ∞ L := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hL_deriv t).differentiableAt, ?_⟩
    have hdeq : deriv L = v := funext fun t => (hL_deriv t).deriv
    rw [hdeq]; exact hv_sm
  have hL_zero : L 0 = 0 := intervalIntegral.integral_same
  have hL_strict : StrictMono L :=
    strictMono_of_deriv_pos fun t => by rw [(hL_deriv t).deriv]; exact lt_of_lt_of_le hc (hv_ge t)
  have hL_diff (a b : ℝ) (hab : a ≤ b) : c_min * (b - a) ≤ L b - L a := by
    have hsub : L b - L a = ∫ ξ in a..b, v ξ := by
      dsimp only [L]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hv_sm.continuous.intervalIntegrable 0 a) (hv_sm.continuous.intervalIntegrable a b),
        add_sub_cancel_left]
    rw [hsub]
    calc c_min * (b - a)
        = ∫ _ in a..b, c_min := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ ξ in a..b, v ξ :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (hv_sm.continuous.intervalIntegrable a b) (fun ξ _ => hv_ge ξ)
  have hL_surj : Function.Surjective L := by
    intro y
    set R : ℝ := |y| / c_min + 1
    have hR : 0 < R := by positivity
    have hlow : L (-R) ≤ y := by
      have h1 := hL_diff (-R) 0 (by linarith)
      rw [hL_zero] at h1
      have h2 : |y| ≤ c_min * R := by
        dsimp only [R]; field_simp [hc.ne']; linarith [hc]
      have h3 := neg_abs_le y
      linarith only [h1, h2, h3]
    have hhigh : y ≤ L R := by
      have h1 := hL_diff 0 R hR.le
      rw [hL_zero] at h1
      have h2 : |y| ≤ c_min * R := by
        dsimp only [R]; field_simp [hc.ne']; linarith [hc]
      have h3 := le_abs_self y
      linarith only [h1, h2, h3]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
      hL_sm.continuous.continuousOn ⟨hlow, hhigh⟩
    exact ⟨t, ht⟩
  let e : ℝ ≃o ℝ := hL_strict.orderIsoOfSurjective L hL_surj
  let τ : ℝ → ℝ := e.symm
  have hτ_sm : ContDiff ℝ ∞ τ :=
    e.toHomeomorph.contDiff_symm_deriv (fun t => (lt_of_lt_of_le hc (hv_ge t)).ne') hL_deriv hL_sm
  have hLτ : ∀ s, L (τ s) = s := fun s => e.apply_symm_apply s
  have hτL : ∀ t, τ (L t) = t := fun t => e.symm_apply_apply t
  have hτ_zero : τ 0 = 0 := by
    calc τ 0 = τ (L 0) := by rw [hL_zero]
      _ = 0 := hτL 0
  have hτ_deriv : ∀ s, HasDerivAt τ (v (τ s))⁻¹ s := fun s => by
    have h1 := hL_deriv (τ s)
    have hne : v (τ s) ≠ 0 := (lt_of_lt_of_le hc (hv_ge (τ s))).ne'
    have hleft : ∀ᶠ y in 𝓝 s, L (τ y) = y := Eventually.of_forall hLτ
    exact HasDerivAt.of_local_left_inverse hτ_sm.continuous.continuousAt h1 hne hleft
  exact ⟨L, τ, hL_sm, hτ_sm, hL_zero, hτ_zero, hL_deriv, hLτ, hτL, hL_strict, e.symm.strictMono, hτ_deriv⟩

private lemma contDiff_deriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

/-! ## Helper: second angular derivative of `u` along `r = ρ_γ` from small slope -/

private lemma cm1_log_angular_second_deriv_bound {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 1000)
    (smooth : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ContDiffAt ℝ ∞ u w)
    (minimal : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, coordinateMeanCurvature (logarithmicGraph u) w = 0)
    (gradient : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
      fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ τ ^ 2 * Real.exp (2 * w.re))
    {ρ_γ θ : ℝ} (hρ : 0 < ρ_γ)
    (hball : ball ((Real.log ρ_γ : ℂ) + (θ : ℂ) * I) 1 ⊆ almostFlatLogRegion ρ₁ ρ₂ α N) :
    let w₀ : ℂ := (Real.log ρ_γ : ℂ) + (θ : ℂ) * I
    |deriv (deriv (fun t : ℝ => u (w₀ + (t : ℂ) * I))) 0| ≤ 7169 * τ * ρ_γ := by
  intro w₀
  have hnorm_e : ‖Complex.exp w₀‖ = ρ_γ := by
    rw [Complex.norm_exp]; simp [w₀, Real.exp_log hρ]
  have hbranch := logarithmic_minimal_graph_cartesian_branch (a := w₀) (u := u)
    (fun z hz => smooth z (hball hz)) (fun z hz => minimal z (hball hz))
  set ũ : ℂ → ℝ := u ∘ logarithmicGraphBranch w₀
  have hũ_sm : ∀ z ∈ ball (0 : ℂ) (ρ_γ / 2), ContDiffAt ℝ ∞ ũ z := fun z hz =>
    (hbranch z (by rwa [hnorm_e])).1
  have hũ_min : ∀ z ∈ ball (0 : ℂ) (ρ_γ / 2), MinimalGraphEquation ũ z := fun z hz =>
    (hbranch z (by rwa [hnorm_e])).2.1
  have hũ_slope : ∀ z ∈ ball (0 : ℂ) (ρ_γ / 2), ‖utsMgGrad ũ z‖ ≤ τ := by
    intro z hz
    have hbz : z ∈ ball (0 : ℂ) (‖Complex.exp w₀‖ / 2) := by rwa [hnorm_e]
    have hmem : logarithmicGraphBranch w₀ z ∈ ball w₀ 1 := (logarithmicGraphBranch_control hbz).1
    have hdu : DifferentiableAt ℝ u (logarithmicGraphBranch w₀ z) :=
      (smooth _ (hball hmem)).differentiableAt (by simp)
    -- Derivative of `logarithmicGraphBranch w₀` at `z`: `d ↦ d * exp (-logarithmicGraphBranch w₀ z)`.
    set b := logarithmicGraphBranch w₀ z
    set e := Complex.exp (-b)
    have hfd_branch : HasFDerivAt (logarithmicGraphBranch w₀)
        (ContinuousLinearMap.mulLeftRight ℝ ℂ 1 e) z := by
      have hdiv_norm : ‖z / Complex.exp w₀‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr (Complex.exp_ne_zero w₀))]
        have hz_lt : ‖z‖ < ‖Complex.exp w₀‖ / 2 := by simpa [mem_ball, dist_zero_right] using hbz
        linarith only [hz_lt, norm_nonneg (Complex.exp w₀)]
      have hslit : 1 + z / Complex.exp w₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_of_norm_lt_one hdiv_norm
      have hd1 : HasDerivAt (fun x : ℂ => 1 + x / Complex.exp w₀) (1 / Complex.exp w₀) z := by
        simpa using ((hasDerivAt_id z).div_const (Complex.exp w₀)).const_add 1
      have hd2 : HasDerivAt (logarithmicGraphBranch w₀)
          ((1 / Complex.exp w₀) / (1 + z / Complex.exp w₀)) z := by
        have := (Complex.hasDerivAt_log hslit).comp z hd1
        have hconst := this.const_add w₀
        exact hconst.congr_deriv (by ring)
      have hval : (1 / Complex.exp w₀) / (1 + z / Complex.exp w₀) = e := by
        have hexp_b : Complex.exp b = Complex.exp w₀ + z := (logarithmicGraphBranch_control hbz).2.2
        have he_eq : e = (Complex.exp w₀ + z)⁻¹ := by
          dsimp only [e]; rw [Complex.exp_neg, hexp_b]
        have hne0 : Complex.exp w₀ ≠ 0 := Complex.exp_ne_zero w₀
        have hne1 : Complex.exp w₀ + z ≠ 0 := by rw [← hexp_b]; exact Complex.exp_ne_zero b
        rw [he_eq]; field_simp [hne0, hne1]
      rw [hval] at hd2
      have hfd := (hd2.hasFDerivAt).restrictScalars ℝ
      convert hfd using 1
      ext d; simp [mul_comm]
    have hcomp : HasFDerivAt ũ
        ((fderiv ℝ u b).comp (ContinuousLinearMap.mulLeftRight ℝ ℂ 1 e)) z :=
      hdu.hasFDerivAt.comp z hfd_branch
    have hsq : ‖utsMgGrad ũ z‖ ^ 2 ≤ τ ^ 2 := by
      rw [uts_mg_grad_norm_sq, hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, one_mul]
      have h1 : fderiv ℝ u b e = e.re * fderiv ℝ u b 1 + e.im * fderiv ℝ u b I := by
        simpa only [smul_eq_mul] using real_linear_complex_expansion (fderiv ℝ u b) e
      have hI : fderiv ℝ u b (I * e) = (-e.im) * fderiv ℝ u b 1 + e.re * fderiv ℝ u b I := by
        have hre : (I * e).re = -e.im := by simp
        have him : (I * e).im = e.re := by simp
        have hex := real_linear_complex_expansion (fderiv ℝ u b) (I * e)
        rw [hre, him] at hex
        simpa only [smul_eq_mul] using hex
      rw [h1, hI]
      have hpyth : (e.re * fderiv ℝ u b 1 + e.im * fderiv ℝ u b I) ^ 2 +
          ((-e.im) * fderiv ℝ u b 1 + e.re * fderiv ℝ u b I) ^ 2 =
          (e.re ^ 2 + e.im ^ 2) * (fderiv ℝ u b 1 ^ 2 + fderiv ℝ u b I ^ 2) := by ring
      rw [hpyth]
      have he_sq : e.re ^ 2 + e.im ^ 2 = Real.exp (-2 * b.re) := by
        have h1' : e.re ^ 2 + e.im ^ 2 = ‖e‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h1', Complex.norm_exp, neg_re, sq, ← Real.exp_add]; congr 1; ring
      rw [he_sq]
      have hg := gradient b (hball hmem)
      have hmul := mul_le_mul_of_nonneg_left hg (Real.exp_pos (-2 * b.re)).le
      have hcancel : Real.exp (-2 * b.re) * (τ ^ 2 * Real.exp (2 * b.re)) = τ ^ 2 := by
        rw [mul_left_comm, ← Real.exp_add, show -2 * b.re + 2 * b.re = 0 by ring, Real.exp_zero, mul_one]
      rwa [hcancel] at hmul
    exact le_of_sq_le_sq hsq hτ0
  -- Curvature scale at `0` via `cm1_small_slope_curvature_bound` and Heinz/curvature second derivative!
  have hcurv0 : chartCurvatureScale (euclideanGraph ũ) 0 ≤ 512 * τ / (ρ_γ / 2) :=
    cm1_small_slope_curvature_bound (half_pos hρ) (hτ.trans (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 3))
      hũ_sm hũ_min hũ_slope
  have hgsq0 : graphSlope ũ 1 0 ^ 2 + graphSlope ũ I 0 ^ 2 ≤ 1 / 4 := by
    have h1 := (hũ_slope 0 (mem_ball_self (half_pos hρ))).trans
      (hτ.trans (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 2))
    have h2 := uts_mg_grad_norm_sq ũ 0
    change fderiv ℝ ũ 0 1 ^ 2 + fderiv ℝ ũ 0 I ^ 2 ≤ 1 / 4
    nlinarith only [h1, h2, norm_nonneg (utsMgGrad ũ 0)]
  -- Second derivative of `t ↦ u (w₀ + i t)` at `0` equals `ρ_γ² * ∂²_{d_θ} ũ(0) - ρ_γ * ∂_{d_r} ũ(0)`
  -- where `d_r = exp(i θ)`, `d_θ = i * exp(i θ)` (both unit vectors!).
  let eθ : ℂ := Complex.exp ((θ : ℂ) * I)
  have heθ_norm : ‖eθ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hexp_w₀ : Complex.exp w₀ = (ρ_γ : ℂ) * eθ := by
    dsimp only [w₀, eθ]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  let γ_c : ℝ → ℂ := fun t => Complex.exp w₀ * (Complex.exp ((t : ℂ) * I) - 1)
  have hγ_eq : (fun t : ℝ => u (w₀ + (t : ℂ) * I)) =ᶠ[𝓝 (0 : ℝ)] (ũ ∘ γ_c) := by
    have hcont_γ : Continuous γ_c := by
      dsimp only [γ_c]
      exact continuous_const.mul ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal).mul continuous_const)).sub continuous_const)
    have hγ0 : γ_c 0 = 0 := by simp [γ_c]
    have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), γ_c t ∈ ball (0 : ℂ) (ρ_γ / 2) ∧ |t| < Real.pi := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), γ_c t ∈ ball (0 : ℂ) (ρ_γ / 2) :=
        hcont_γ.continuousAt.eventually (by rw [hγ0]; exact ball_mem_nhds 0 (half_pos hρ))
      have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < Real.pi := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos] with t ht
        exact abs_lt.mpr ht
      exact h1.and h2
    filter_upwards [hnhds] with t ⟨ht_ball, ht_pi⟩
    dsimp only [Function.comp_apply, ũ, logarithmicGraphBranch, γ_c]
    have hne : Complex.exp w₀ ≠ 0 := Complex.exp_ne_zero w₀
    have hdiv : 1 + Complex.exp w₀ * (Complex.exp ((t : ℂ) * I) - 1) / Complex.exp w₀ =
        Complex.exp ((t : ℂ) * I) := by
      rw [mul_div_cancel_left₀ _ hne]; ring
    rw [hdiv]
    have him : ((t : ℂ) * I).im ∈ Ioc (-Real.pi) Real.pi := by
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      have := abs_lt.mp ht_pi
      exact ⟨this.1, this.2.le⟩
    rw [Complex.log_exp him.1 him.2]
  have hγ_d1 (t : ℝ) : HasDerivAt γ_c (Complex.exp w₀ * (I * Complex.exp ((t : ℂ) * I))) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
    have h2 := (h1.cexp).sub_const (1 : ℂ)
    have h3 := h2.const_mul (Complex.exp w₀)
    convert h3 using 1; ring
  have hγ_d2 : HasDerivAt (fun t : ℝ => Complex.exp w₀ * (I * Complex.exp ((t : ℂ) * I)))
      (-(Complex.exp w₀)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I 0 := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I
    have h2 := ((h1.cexp).const_mul I).const_mul (Complex.exp w₀)
    convert h2 using 1
    simp only [ofReal_zero, zero_mul, Complex.exp_zero]
    have hII : I * I = -1 := Complex.I_mul_I
    calc -(Complex.exp w₀) = Complex.exp w₀ * (-1) := by ring
      _ = Complex.exp w₀ * (I * (1 * I)) := by rw [← hII]; ring
  have hũ_c2 : ContDiffAt ℝ 2 ũ 0 := (hũ_sm 0 (mem_ball_self (half_pos hρ))).of_le (by norm_num)
  have hcomp_d1 : deriv (ũ ∘ γ_c) =ᶠ[𝓝 (0 : ℝ)]
      fun t => fderiv ℝ ũ (γ_c t) (Complex.exp w₀ * (I * Complex.exp ((t : ℂ) * I))) := by
    have hcont_γ : Continuous γ_c :=
      continuous_const.mul ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal).mul continuous_const)).sub continuous_const)
    filter_upwards [hcont_γ.continuousAt.eventually
      (by simp only [γ_c, ofReal_zero, zero_mul, Complex.exp_zero, sub_self, mul_zero]
          exact ball_mem_nhds 0 (half_pos hρ))] with t ht
    have hdu := (hũ_sm (γ_c t) ht).differentiableAt (by simp)
    exact (hdu.hasFDerivAt.comp_hasDerivAt t (hγ_d1 t)).deriv
  have hcomp_d2 : deriv (deriv (ũ ∘ γ_c)) 0 =
      fderiv ℝ (fderiv ℝ ũ) 0 (Complex.exp w₀ * I) (Complex.exp w₀ * I) +
        fderiv ℝ ũ 0 (-(Complex.exp w₀)) := by
    rw [hcomp_d1.deriv_eq]
    have hγ0 : γ_c 0 = 0 := by simp [γ_c]
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ũ) 0 :=
      (hũ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ ũ (γ_c t))
        (fderiv ℝ (fderiv ℝ ũ) 0 (Complex.exp w₀ * I)) 0 := by
      have h0 := hγ_d1 0
      simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
      have hfd_at : DifferentiableAt ℝ (fderiv ℝ ũ) (γ_c 0) := hγ0.symm ▸ hfd_diff
      have hcomp := hfd_at.hasFDerivAt.comp_hasDerivAt 0 h0
      rw [hγ0] at hcomp; exact hcomp
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ ũ (γ_c t) (Complex.exp w₀ * (I * Complex.exp ((t : ℂ) * I))))
        (fderiv ℝ (fderiv ℝ ũ) 0 (Complex.exp w₀ * I) (Complex.exp w₀ * I) +
          fderiv ℝ ũ 0 (-(Complex.exp w₀))) 0 := by
      have hclm := h1.clm_apply hγ_d2
      simp only [hγ0, ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hclm
      exact hclm
    exact h2.deriv
  have hdd_eq : deriv (deriv (fun t : ℝ => u (w₀ + (t : ℂ) * I))) 0 = deriv (deriv (ũ ∘ γ_c)) 0 :=
    (hγ_eq.deriv).deriv_eq
  rw [hdd_eq, hcomp_d2]
  -- Bound the two terms: `|D²ũ(0)(ρ_γ * d_θ, ρ_γ * d_θ)| ≤ 7168 * τ * ρ_γ` and `|Dũ(0)(-ρ_γ eθ)| ≤ τ * ρ_γ`.
  let dθ : ℂ := eθ * I
  have hdθ_norm : ‖dθ‖ ≤ 1 := by simp [dθ, heθ_norm]
  have hterm1 : |fderiv ℝ (fderiv ℝ ũ) 0 (Complex.exp w₀ * I) (Complex.exp w₀ * I)| ≤
      7168 * τ * ρ_γ := by
    have hscale : Complex.exp w₀ * I = ρ_γ • dθ := by
      rw [hexp_w₀, Complex.real_smul]; dsimp only [dθ]; ring
    rw [hscale]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hhe := minimal_graph_second_derivative_le_curvature hũ_c2 (hũ_min 0 (mem_ball_self (half_pos hρ)))
      hgsq0 hdθ_norm
    have heq_d2 : fderiv ℝ (fun x => fderiv ℝ ũ x dθ) 0 dθ = fderiv ℝ (fderiv ℝ ũ) 0 dθ dθ := by
      have hfd := (hũ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [(hfd.hasFDerivAt.clm_apply (hasFDerivAt_const dθ 0)).fderiv]; simp
    rw [heq_d2] at hhe
    have hbd : |fderiv ℝ (fderiv ℝ ũ) 0 dθ dθ| ≤ 7168 * τ / ρ_γ := by
      calc |fderiv ℝ (fderiv ℝ ũ) 0 dθ dθ|
          ≤ 7 * chartCurvatureScale (euclideanGraph ũ) 0 := hhe
        _ ≤ 7 * (512 * τ / (ρ_γ / 2)) := mul_le_mul_of_nonneg_left hcurv0 (by norm_num)
        _ = 7168 * τ / ρ_γ := by field_simp [hρ.ne']; ring
    rw [abs_mul, abs_mul, abs_of_pos hρ]
    calc ρ_γ * (ρ_γ * |fderiv ℝ (fderiv ℝ ũ) 0 dθ dθ|)
        ≤ ρ_γ * (ρ_γ * (7168 * τ / ρ_γ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd hρ.le) hρ.le
      _ = 7168 * τ * ρ_γ := by field_simp [hρ.ne']
  have hterm2 : |fderiv ℝ ũ 0 (-(Complex.exp w₀))| ≤ τ * ρ_γ := by
    set d : ℂ := -(Complex.exp w₀)
    have hnorm : ‖d‖ = ρ_γ := by dsimp only [d]; rw [norm_neg, hnorm_e]
    have hexp := real_linear_complex_expansion (fderiv ℝ ũ 0) d
    simp only [smul_eq_mul] at hexp; rw [hexp]
    have hdsq : d.re ^ 2 + d.im ^ 2 = ρ_γ ^ 2 := by
      rw [← hnorm, Complex.sq_norm, Complex.normSq_apply]; ring
    have hgsq : fderiv ℝ ũ 0 1 ^ 2 + fderiv ℝ ũ 0 I ^ 2 ≤ τ ^ 2 := by
      have hgn := hũ_slope 0 (mem_ball_self (half_pos hρ))
      rw [← uts_mg_grad_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hgn 2
    apply abs_le_of_sq_le_sq _ (by positivity)
    have hcs : (d.re * fderiv ℝ ũ 0 1 + d.im * fderiv ℝ ũ 0 I) ^ 2 ≤
        (d.re ^ 2 + d.im ^ 2) * (fderiv ℝ ũ 0 1 ^ 2 + fderiv ℝ ũ 0 I ^ 2) := by
      nlinarith only [sq_nonneg (d.re * fderiv ℝ ũ 0 I - d.im * fderiv ℝ ũ 0 1)]
    rw [hdsq] at hcs
    nlinarith only [hcs, hgsq, sq_nonneg ρ_γ]
  exact (abs_add_le _ _).trans (by linarith only [hterm1, hterm2])

private theorem cm1_circle_ball_subset_region {r₂ R₂ α ρ_γ θ₀ T t₀ : ℝ} {N : ℕ}
    (hr₂ : 0 < r₂) (hρ : 0 < ρ_γ) (hρ_lo : r₂ < ρ_γ / 3) (hρ_hi : 3 * ρ_γ < R₂)
    (hθ_lo : α + 2 < θ₀) (hθ_hi : θ₀ + T + 2 < α + 2 * Real.pi * (N : ℝ))
    (hts : t₀ ∈ Icc (0 : ℝ) T) :
    ball ((Real.log ρ_γ : ℂ) + ((θ₀ + t₀ : ℝ) : ℂ) * I) 1 ⊆ almostFlatLogRegion r₂ R₂ α N := by
  set w₀ : ℂ := (Real.log ρ_γ : ℂ) + ((θ₀ + t₀ : ℝ) : ℂ) * I with hw₀_def
  intro z hz
  have hdist : ‖z - w₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
  have hre_diff : |z.re - Real.log ρ_γ| < 1 := by
    have h1 : |z.re - w₀.re| ≤ ‖z - w₀‖ := by simpa [sub_re] using Complex.abs_re_le_norm (z - w₀)
    have hwre : w₀.re = Real.log ρ_γ := by simp [hw₀_def]
    rw [hwre] at h1; exact lt_of_le_of_lt h1 hdist
  have him_diff : |z.im - (θ₀ + t₀)| < 1 := by
    have h1 : |z.im - w₀.im| ≤ ‖z - w₀‖ := by simpa [sub_im] using Complex.abs_im_le_norm (z - w₀)
    have hwim : w₀.im = θ₀ + t₀ := by simp [hw₀_def]
    rw [hwim] at h1; exact lt_of_le_of_lt h1 hdist
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog3 : 1 < Real.log 3 := by rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact he1
  have hre_lo : Real.log r₂ < z.re := by
    have h1 : Real.log r₂ < Real.log (ρ_γ / 3) := Real.log_lt_log hr₂ (by linarith only [hρ_lo])
    rw [Real.log_div hρ.ne' (by norm_num)] at h1
    linarith only [h1, hlog3, (abs_lt.mp hre_diff).1]
  have hre_hi : z.re < Real.log R₂ := by
    have h1 : Real.log (3 * ρ_γ) < Real.log R₂ := Real.log_lt_log (by positivity) (by linarith only [hρ_hi])
    rw [Real.log_mul (by norm_num) hρ.ne'] at h1
    linarith only [h1, hlog3, (abs_lt.mp hre_diff).2]
  exact ⟨hre_lo, hre_hi,
    by linarith only [hθ_lo, hts.1, (abs_lt.mp him_diff).1],
    by linarith only [hθ_hi, hts.2, (abs_lt.mp him_diff).2]⟩

private theorem cm1_circle_speed_le_two_mul {u : ℂ → ℝ} {ρ_γ θ τ : ℝ}
    (hρ : 0 < ρ_γ) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 1000)
    (hdu : DifferentiableAt ℝ u ((Real.log ρ_γ : ℂ) + (θ : ℂ) * I))
    (hgrad : fderiv ℝ u ((Real.log ρ_γ : ℂ) + (θ : ℂ) * I) 1 ^ 2 +
        fderiv ℝ u ((Real.log ρ_γ : ℂ) + (θ : ℂ) * I) I ^ 2 ≤
      τ ^ 2 * Real.exp (2 * ((Real.log ρ_γ : ℂ) + (θ : ℂ) * I).re)) :
    ‖coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) ((Real.log ρ_γ : ℂ) + (θ : ℂ) * I) I)‖ ≤
      2 * ρ_γ := by
  set wt : ℂ := (Real.log ρ_γ : ℂ) + (θ : ℂ) * I
  have hsq : ‖coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) wt I)‖ ^ 2 =
      ρ_γ ^ 2 + (fderiv ℝ u wt I) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, logarithmicGraph_fderiv hdu I,
      coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
    have hexp_re : (Complex.exp wt).re = ρ_γ * Real.cos θ := by
      rw [show wt = (Real.log ρ_γ : ℂ) + (θ : ℂ) * I from rfl, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log hρ, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hexp_im : (Complex.exp wt).im = ρ_γ * Real.sin θ := by
      rw [show wt = (Real.log ρ_γ : ℂ) + (θ : ℂ) * I from rfl, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log hρ, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.mul_re, Complex.mul_im,
      I_re, I_im, hexp_re, hexp_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hexp2 : Real.exp (2 * wt.re) = ρ_γ ^ 2 := by
    rw [show wt.re = Real.log ρ_γ by simp [wt], show 2 * Real.log ρ_γ = Real.log ρ_γ + Real.log ρ_γ by ring,
      Real.exp_add, Real.exp_log hρ, sq]
  rw [hexp2] at hgrad
  have hτ2 : τ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
  exact le_of_sq_le_sq (by nlinarith [hsq, hgrad, hτ2, sq_nonneg (fderiv ℝ u wt 1), sq_nonneg ρ_γ]) (by positivity)

private theorem cm1_circle_curv_algebra {ρ_γ τ v_t nW_t u_θ u_ρ u_θθ num : ℝ}
    (hρ : 0 < ρ_γ) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 1000) (hv_pos : 0 < v_t) (hn_pos : 0 < nW_t)
    (hE1_sq : v_t ^ 2 = ρ_γ ^ 2 + u_θ ^ 2)
    (hnW_sq : nW_t ^ 2 = ρ_γ ^ 2 + ρ_γ ^ 2 * u_ρ ^ 2 / v_t ^ 2)
    (hnum_eq : num = ρ_γ ^ 2 - u_θθ * u_ρ * (ρ_γ ^ 2 / v_t ^ 2))
    (huθ_abs : |u_θ| ≤ τ * ρ_γ) (huρ_abs : |u_ρ| ≤ τ * ρ_γ)
    (huθθ_abs : |u_θθ| ≤ 7169 * τ * ρ_γ) :
    1 / (2 * ρ_γ) ≤ num / (v_t ^ 2 * nW_t) ∧ num / (v_t ^ 2 * nW_t) ≤ 2 / ρ_γ := by
  have hv_lo : ρ_γ ≤ v_t := le_of_sq_le_sq (by nlinarith only [hE1_sq, sq_nonneg u_θ]) hv_pos.le
  have hv_hi : v_t ≤ (11 / 10 : ℝ) * ρ_γ := by
    have hsq : v_t ^ 2 ≤ ((11 / 10 : ℝ) * ρ_γ) ^ 2 := by
      have huθ2 : u_θ ^ 2 ≤ (τ * ρ_γ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huθ_abs 2
      have hτ2 : τ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
      nlinarith only [hE1_sq, huθ2, hτ2, sq_nonneg ρ_γ]
    exact le_of_sq_le_sq hsq (by positivity)
  have hnW_lo : ρ_γ ≤ nW_t := by
    have hsq : ρ_γ ^ 2 ≤ nW_t ^ 2 := by rw [hnW_sq]; linarith [show 0 ≤ ρ_γ ^ 2 * u_ρ ^ 2 / v_t ^ 2 by positivity]
    exact le_of_sq_le_sq hsq hn_pos.le
  have hnW_hi : nW_t ≤ (11 / 10 : ℝ) * ρ_γ := by
    have hsq : nW_t ^ 2 ≤ ((11 / 10 : ℝ) * ρ_γ) ^ 2 := by
      have hratio : ρ_γ ^ 2 / v_t ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos hv_pos 2)]; nlinarith only [hE1_sq, sq_nonneg u_θ]
      have huρ2 : u_ρ ^ 2 ≤ (τ * ρ_γ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huρ_abs 2
      have hτ2 : τ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
      have hterm : ρ_γ ^ 2 * u_ρ ^ 2 / v_t ^ 2 ≤ u_ρ ^ 2 := by
        rw [mul_div_right_comm]; exact mul_le_of_le_one_left (sq_nonneg u_ρ) hratio
      nlinarith only [hnW_sq, hterm, huρ2, hτ2, sq_nonneg ρ_γ]
    exact le_of_sq_le_sq hsq (by positivity)
  have herr_abs : |u_θθ * u_ρ * (ρ_γ ^ 2 / v_t ^ 2)| ≤ (1 / 10 : ℝ) * ρ_γ ^ 2 := by
    have hratio_le : ρ_γ ^ 2 / v_t ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hv_pos 2)]; nlinarith only [hE1_sq, sq_nonneg u_θ]
    have hratio_nn : 0 ≤ ρ_γ ^ 2 / v_t ^ 2 := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hratio_nn]
    have hprod : |u_θθ| * |u_ρ| ≤ (7169 * τ * ρ_γ) * (τ * ρ_γ) :=
      mul_le_mul huθθ_abs huρ_abs (abs_nonneg _) (by positivity)
    have hτ2 : τ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
    have h1 : |u_θθ| * |u_ρ| * (ρ_γ ^ 2 / v_t ^ 2) ≤ |u_θθ| * |u_ρ| :=
      mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hratio_le
    nlinarith only [h1, hprod, hτ2, sq_nonneg ρ_γ]
  have hnum_lo : (9 / 10 : ℝ) * ρ_γ ^ 2 ≤ num := by rw [hnum_eq]; linarith only [(abs_le.mp herr_abs).2]
  have hnum_hi : num ≤ (11 / 10 : ℝ) * ρ_γ ^ 2 := by rw [hnum_eq]; linarith only [(abs_le.mp herr_abs).1]
  have hden_lo : ρ_γ ^ 3 ≤ v_t ^ 2 * nW_t := by
    have h1 : ρ_γ ^ 2 ≤ v_t ^ 2 := pow_le_pow_left₀ hρ.le hv_lo 2
    nlinarith only [h1, hnW_lo, hρ, sq_nonneg ρ_γ]
  have hden_hi : v_t ^ 2 * nW_t ≤ (14 / 10 : ℝ) * ρ_γ ^ 3 := by
    have h1 : v_t ^ 2 ≤ ((11 / 10 : ℝ) * ρ_γ) ^ 2 := pow_le_pow_left₀ hv_pos.le hv_hi 2
    nlinarith only [h1, hnW_hi, hρ, sq_nonneg ρ_γ]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hnum_lo, hden_hi, hρ, sq_nonneg ρ_γ]
  · rw [div_le_div_iff₀ (by positivity) hρ]
    nlinarith only [hnum_hi, hden_lo, hρ, sq_nonneg ρ_γ]

/-! ## Main theorem: unit-speed circle `AlmostFlatNormalCurve` with `1/(2ρ_γ) ≤ k_g ≤ 2/ρ_γ` -/

/-- **Full unit-speed circle `AlmostFlatNormalCurve` with exact arclength bijection and outward
radial derivative**: produces a globally smooth `AlmostFlatNormalCurve g ν`, its strictly
increasing smooth inverse arclength map `τ_arc : ℝ → ℝ` (`τ_arc 0 = 0`, `τ_arc s_end = T`,
speed `∈ [ρ_γ, 2 ρ_γ]`), geodesic curvature in `[1 / (2 * ρ_γ), 2 / ρ_γ]` on `[0, s_end]`, and
strictly positive outward radial pushforward component of `(ν s).snd` on `[0, s_end]`. -/
theorem cm1_circle_arclength_normal_curve_full
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {Ψ : ℂ → M} {u : ℂ → ℝ} {r₂ R₂ α : ℝ} {N : ℕ} {τ : ℝ}
    (mg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r₂ R₂ α N τ)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 1000)
    {ρ_γ θ₀ T : ℝ} (hr₂ : 0 < r₂) (hρ_lo : r₂ < ρ_γ / 3) (hρ_hi : 3 * ρ_γ < R₂)
    (hT : 0 < T) (hθ_lo : α + 2 < θ₀) (hθ_hi : θ₀ + T + 2 < α + 2 * Real.pi * (N : ℝ)) :
    ∃ (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (τ_arc : ℝ → ℝ) (s_end : ℝ),
      AlmostFlatNormalCurve g ν ∧
      (∀ s, (ν s).proj ∈ Ψ '' almostFlatLogRegion (ρ_γ / 2) (2 * ρ_γ) α N) ∧
      StrictMono τ_arc ∧ Continuous τ_arc ∧ τ_arc 0 = 0 ∧ τ_arc s_end = T ∧
      (∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ s_end →
        ρ_γ * (τ_arc s₂ - τ_arc s₁) ≤ s₂ - s₁ ∧ s₂ - s₁ ≤ 2 * ρ_γ * (τ_arc s₂ - τ_arc s₁)) ∧
      (∀ s ∈ Icc (0 : ℝ) s_end,
        (ν s).proj = Ψ ((Real.log ρ_γ : ℂ) + ((θ₀ + τ_arc s : ℝ) : ℂ) * I)) ∧
      (∀ s ∈ Icc (0 : ℝ) s_end,
        1 / (2 * ρ_γ) ≤ almostFlatGeodesicCurvature Y ν s ∧
        almostFlatGeodesicCurvature Y ν s ≤ 2 / ρ_γ) ∧
      (∀ s ∈ Icc (0 : ℝ) s_end,
        0 < (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ν s).proj
            (ν s).snd).ofLp 0 * Real.cos (θ₀ + τ_arc s) +
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ν s).proj
            (ν s).snd).ofLp 1 * Real.sin (θ₀ + τ_arc s)) := by
  have hρ : 0 < ρ_γ := by linarith only [hr₂, hρ_lo]
  set W : Set ℂ := almostFlatLogRegion (ρ_γ / 2) (2 * ρ_γ) α N
  have hW_sub : W ⊆ almostFlatLogRegion r₂ R₂ α N := fun w hw =>
    ⟨(Real.log_lt_log hr₂ (by linarith only [hρ_lo, hρ])).trans hw.1,
     hw.2.1.trans (Real.log_lt_log (by positivity) (by linarith only [hρ_hi, hρ])), hw.2.2.1, hw.2.2.2⟩
  -- 1. Build the periodic smooth unit-speed racetrack `c : ℝ → W` matching `{log ρ_γ} × [θ₀ - 1, θ₀ + T + 1]`,
  -- then shift by `1` so `c_sh t = log ρ_γ + (θ₀ + t) * I` on the FULL OPEN interval `Ioo (-1) (T + 1)`!
  obtain ⟨c_raw, P, _, hc_raw_sm, _, hc_raw_unit, hc_raw_seg, hc_raw_rect⟩ :=
    cm1_racetrack_in_rectangle (a₀ := Real.log (ρ_γ / 2)) (b₀ := Real.log (2 * ρ_γ))
      (c₀ := α) (d₀ := α + 2 * Real.pi * (N : ℝ)) (r₀ := Real.log ρ_γ) (θ₀ := θ₀ - 1) (T := T + 2)
      (by linarith only [hT]) (Real.log_lt_log (by positivity) (by linarith only [hρ]))
      (Real.log_lt_log hρ (by linarith only [hρ]))
      (by linarith only [hθ_lo]) (by linarith only [hθ_hi])
  let c : ℝ → ℂ := fun t => c_raw (t + 1)
  have hc_sm : ContDiff ℝ ∞ c := hc_raw_sm.comp (contDiff_id.add contDiff_const)
  have hc_unit : ∀ t, ‖deriv c t‖ = 1 := fun t => by
    have h1 : deriv c t = deriv c_raw (t + 1) := deriv_comp_add_const c_raw 1 t
    rw [h1]; exact hc_raw_unit (t + 1)
  have hc_seg_open : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), c t = (Real.log ρ_γ : ℂ) + ((θ₀ + t : ℝ) : ℂ) * I := by
    intro t ht
    have hmem : t + 1 ∈ Icc (0 : ℝ) (T + 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hc_raw_seg (t + 1) hmem
    have hθ_eq : θ₀ - 1 + (t + 1) = θ₀ + t := by ring
    dsimp only [c]; rw [h1, hθ_eq]
  have hc_seg : ∀ t ∈ Icc (0 : ℝ) T, c t = (Real.log ρ_γ : ℂ) + ((θ₀ + t : ℝ) : ℂ) * I :=
    fun t ht => hc_seg_open t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc_W : ∀ t, c t ∈ W := fun t => hc_raw_rect (t + 1)
  have hc_reg : ∀ t, c t ∈ almostFlatLogRegion r₂ R₂ α N := fun t => hW_sub (hc_W t)
  -- 2. Smoothness of `Ψ` on `W` and Euclidean velocity frames `E₁, E₂` along `c`.
  have hΨ_sm : ∀ w ∈ W, ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Ψ w := fun w hw =>
    cm1_multigraph_param_contMDiffAt regular mg (hW_sub hw)
  let Γ : ℝ → Fin 3 → ℝ := fun t => logarithmicGraph u (c t)
  have hΓ_eq : ∀ t, Y (Ψ (c t)) = Γ t := fun t => mg.graph (c t) (hc_reg t)
  have hΓ_sm : ContDiff ℝ ∞ Γ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (logarithmicGraph_contDiffAt (mg.smooth (c t) (hc_reg t))).comp t hc_sm.contDiffAt
  let Γ_euc : ℝ → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Γ
  have hΓ_euc_sm : ContDiff ℝ ∞ Γ_euc := coordinateToEuclidean.contDiff.comp hΓ_sm
  -- Define `E₁(t) = d(Γ_euc)(t)` and `E₂(t) = d(coord ∘ logGraph u)(c t)(-I * deriv c t)`.
  let E₁ : ℝ → SurfaceEuclideanSpace := deriv Γ_euc
  let E₂ : ℝ → SurfaceEuclideanSpace := fun t =>
    coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (c t) (-I * deriv c t))
  have hE₁_eq (t : ℝ) : E₁ t = coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (c t) (deriv c t)) := by
    dsimp only [E₁, Γ_euc, Γ]
    have h1 := ((logarithmicGraph_contDiffAt (mg.smooth (c t) (hc_reg t))).differentiableAt (by simp)).hasFDerivAt
    have h2 := coordinateToEuclidean.hasFDerivAt.comp (c t) h1
    exact (h2.comp_hasDerivAt t (hc_sm.differentiable (by simp) t).hasDerivAt).deriv
  have hE₁_sm : ContDiff ℝ ∞ E₁ := contDiff_deriv_infty hΓ_euc_sm
  have hE₂_sm : ContDiff ℝ ∞ E₂ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hlg : ContDiffAt ℝ ∞ (logarithmicGraph u) (c t) :=
      logarithmicGraph_contDiffAt (mg.smooth (c t) (hc_reg t))
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (logarithmicGraph u)) (c t) :=
      hlg.fderiv_right (m := ∞) (by simp)
    have hdc : ContDiffAt ℝ ∞ (fun s => -I * deriv c s) t :=
      contDiffAt_const.mul (contDiff_deriv_infty hc_sm).contDiffAt
    exact coordinateToEuclidean.contDiff.contDiffAt.comp _
      ((hfd.comp t hc_sm.contDiffAt).clm_apply hdc)
  -- Lower bound `‖E₁ t‖ ≥ ρ_γ / 2` and `‖W_euc t‖ ≥ ρ_γ / 2` EVERYWHERE on `ℝ`!
  have hhoriz_norm (t : ℝ) (z : ℂ) :
      Real.exp (c t).re * ‖z‖ ≤
        ‖coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (c t) z)‖ := by
    have hdu := (mg.smooth (c t) (hc_reg t)).differentiableAt (by simp)
    rw [logarithmicGraph_fderiv hdu z]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hsq : (z * Complex.exp (c t)).re ^ 2 + (z * Complex.exp (c t)).im ^ 2 =
        (Real.exp (c t).re * ‖z‖) ^ 2 := by
      have h1 : (z * Complex.exp (c t)).re ^ 2 + (z * Complex.exp (c t)).im ^ 2 =
          ‖z * Complex.exp (c t)‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, norm_mul, Complex.norm_exp]; ring
    nlinarith only [hsq, sq_nonneg (fderiv ℝ u (c t) z)]
  have hE₁_ge (t : ℝ) : ρ_γ / 2 ≤ ‖E₁ t‖ := by
    rw [hE₁_eq t]
    have h1 := hhoriz_norm t (deriv c t)
    rw [hc_unit t, mul_one] at h1
    have h2 : ρ_γ / 2 < Real.exp (c t).re := by
      have := Real.exp_lt_exp.mpr (hc_W t).1
      rwa [Real.exp_log (by positivity)] at this
    exact h2.le.trans h1
  -- Speed `v(t) = ‖E₁ t‖`, smooth & `≥ ρ_γ / 2`, and arc-length inverse `τ : ℝ → ℝ`.
  let v : ℝ → ℝ := fun t => ‖E₁ t‖
  have hv_sm : ContDiff ℝ ∞ v := by
    have hsq : ContDiff ℝ ∞ (fun t => inner ℝ (E₁ t) (E₁ t)) := hE₁_sm.inner ℝ hE₁_sm
    have hpos : ∀ t, inner ℝ (E₁ t) (E₁ t) ≠ 0 := fun t => by
      rw [real_inner_self_eq_norm_sq]
      exact (pow_pos (lt_of_lt_of_le (half_pos hρ) (hE₁_ge t)) 2).ne'
    have hveq : v = fun t => Real.sqrt (inner ℝ (E₁ t) (E₁ t)) := funext fun t => by
      dsimp only [v]; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hveq]
    exact hsq.sqrt hpos
  obtain ⟨L, τ_arc, _, hτ_sm, hL_zero, hτ_zero, hL_deriv, hLτ, hτL, _, hτ_strict, hτ_deriv⟩ :=
    cm1_arclength_inverse (half_pos hρ) hv_sm hE₁_ge
  -- Gram-Schmidt outward normal in `ℂ` along `c`:
  let a_gs : ℝ → ℝ := fun t => inner ℝ (E₂ t) (E₁ t) / inner ℝ (E₁ t) (E₁ t)
  let W_euc : ℝ → SurfaceEuclideanSpace := fun t => E₂ t - a_gs t • E₁ t
  have ha_sm : ContDiff ℝ ∞ a_gs :=
    (hE₂_sm.inner ℝ hE₁_sm).div (hE₁_sm.inner ℝ hE₁_sm) fun t => by
      rw [real_inner_self_eq_norm_sq]
      exact (pow_pos (lt_of_lt_of_le (half_pos hρ) (hE₁_ge t)) 2).ne'
  have hWeuc_sm : ContDiff ℝ ∞ W_euc := hE₂_sm.sub (ha_sm.smul hE₁_sm)
  have hWeuc_eq (t : ℝ) :
      W_euc t = coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (c t)
        (-I * deriv c t - a_gs t • deriv c t)) := by
    dsimp only [W_euc, E₂]
    rw [hE₁_eq t, map_sub, map_smul, map_sub, map_smul]
  have hWeuc_ge (t : ℝ) : ρ_γ / 2 ≤ ‖W_euc t‖ := by
    rw [hWeuc_eq t]
    have h1 := hhoriz_norm t (-I * deriv c t - a_gs t • deriv c t)
    have hnorm_ge : 1 ≤ ‖-I * deriv c t - a_gs t • deriv c t‖ := by
      have hfac : -I * deriv c t - a_gs t • deriv c t = (-(a_gs t : ℂ) - I) * deriv c t := by
        rw [Complex.real_smul]; ring
      rw [hfac, norm_mul, hc_unit t, mul_one]
      have hsq : 1 ≤ ‖(-(a_gs t : ℂ) - I)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, neg_re, ofReal_re, I_re, sub_zero, sub_im, neg_im, ofReal_im, neg_zero,
          I_im, zero_sub, mul_neg, neg_mul, neg_neg, mul_one]
        nlinarith only [sq_nonneg (a_gs t)]
      exact le_of_sq_le_sq (by simpa using hsq) (norm_nonneg _)
    have h2 : ρ_γ / 2 < Real.exp (c t).re := by
      have := Real.exp_lt_exp.mpr (hc_W t).1
      rwa [Real.exp_log (by positivity)] at this
    calc ρ_γ / 2 ≤ Real.exp (c t).re := h2.le
      _ = Real.exp (c t).re * 1 := (mul_one _).symm
      _ ≤ Real.exp (c t).re * ‖-I * deriv c t - a_gs t • deriv c t‖ :=
          mul_le_mul_of_nonneg_left hnorm_ge (Real.exp_pos _).le
      _ ≤ _ := h1
  have hWeuc_orth (t : ℝ) : inner ℝ (E₁ t) (W_euc t) = 0 := by
    dsimp only [W_euc, a_gs]
    rw [inner_sub_right, inner_smul_right, real_inner_comm (E₁ t) (E₂ t)]
    have hne : inner ℝ (E₁ t) (E₁ t) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact (pow_pos (lt_of_lt_of_le (half_pos hρ) (hE₁_ge t)) 2).ne'
    field_simp [hne]; ring
  let nW : ℝ → ℝ := fun t => ‖W_euc t‖
  have hnW_sm : ContDiff ℝ ∞ nW := by
    have hsq : ContDiff ℝ ∞ (fun t => inner ℝ (W_euc t) (W_euc t)) := hWeuc_sm.inner ℝ hWeuc_sm
    have hpos : ∀ t, inner ℝ (W_euc t) (W_euc t) ≠ 0 := fun t => by
      rw [real_inner_self_eq_norm_sq]
      exact (pow_pos (lt_of_lt_of_le (half_pos hρ) (hWeuc_ge t)) 2).ne'
    have hneq : nW = fun t => Real.sqrt (inner ℝ (W_euc t) (W_euc t)) := funext fun t => by
      dsimp only [nW]; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hneq]
    exact hsq.sqrt hpos
  let w_unit : ℝ → ℂ := fun t => (nW t)⁻¹ • (-I * deriv c t - a_gs t • deriv c t)
  have hw_unit_sm : ContDiff ℝ ∞ w_unit :=
    (hnW_sm.inv fun t => (lt_of_lt_of_le (half_pos hρ) (hWeuc_ge t)).ne').smul
      ((contDiff_const.mul (contDiff_deriv_infty hc_sm)).sub (ha_sm.smul (contDiff_deriv_infty hc_sm)))
  -- Push forward `(c (τ s), w_unit (τ s))` via `tangentMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ`!
  let ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M := fun s =>
    tangentMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ (TotalSpace.mk' ℂ (c (τ_arc s)) (w_unit (τ_arc s)))
  -- Key differential identity: `mfderiv (coord ∘ Y) (Ψ w) (mfderiv Ψ w z) = coord (fderiv (logGraph u) w z)`.
  have hchain_Y (w : ℂ) (hw : w ∈ W) (z : ℂ) :
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Ψ w)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ w z) =
        coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) w z) := by
    have hmdY : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Ψ w) :=
      (coordinateToEuclidean.contDiff.contMDiff.comp smooth).mdifferentiable (by simp) (Ψ w)
    have hmdΨ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ w := (hΨ_sm w hw).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp w hmdY hmdΨ
    have h1 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ((coordinateToEuclidean ∘ Y) ∘ Ψ) w z =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Ψ w)
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ w z) := by
      rw [hcomp]; rfl
    rw [← h1]
    have hev : ((coordinateToEuclidean ∘ Y) ∘ Ψ) =ᶠ[𝓝 w] coordinateToEuclidean ∘ logarithmicGraph u := by
      filter_upwards [(isOpen_almostFlatLogRegion (ρ_γ / 2) (2 * ρ_γ) α N).mem_nhds hw] with w' hw'
      change coordinateToEuclidean (Y (Ψ w')) = coordinateToEuclidean (logarithmicGraph u w')
      have hg' : Y (Ψ w') = logarithmicGraph u w' := by simpa using mg.graph w' (hW_sub hw')
      rw [hg']
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv]
    have hlg := ((logarithmicGraph_contDiffAt (mg.smooth w (hW_sub hw))).differentiableAt (by simp)).hasFDerivAt
    rw [(coordinateToEuclidean.hasFDerivAt.comp w hlg).fderiv]; rfl
  -- Pushforward of velocity `dY (almostFlatCurveVelocity ν s) = (v (τ s))⁻¹ • E₁ (τ s)`.
  have hvel_euc (s : ℝ) :
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ν s).proj
        (almostFlatCurveVelocity ν s) = (v (τ_arc s))⁻¹ • E₁ (τ_arc s) := by
    have hproj : (fun σ => (ν σ).proj) = fun σ => Ψ (c (τ_arc σ)) := rfl
    have hmdΨ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ (c (τ_arc s)) :=
      (hΨ_sm (c (τ_arc s)) (hc_W (τ_arc s))).mdifferentiableAt (by simp)
    have hmd_cτ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun σ => c (τ_arc σ)) s :=
      (hc_sm.comp hτ_sm).contMDiff.mdifferentiable (by simp) s
    have hvel : almostFlatCurveVelocity ν s =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ (c (τ_arc s)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun σ => c (τ_arc σ)) s 1) := by
      unfold almostFlatCurveVelocity
      rw [hproj]
      have hc1 := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℂ)) (I'' := 𝓘(ℝ,ℂ)) s hmdΨ hmd_cτ
      exact congrArg (fun L => L 1) hc1
    rw [hvel]
    have hstep := hchain_Y (c (τ_arc s)) (hc_W (τ_arc s))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun σ => c (τ_arc σ)) s 1)
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Ψ (c (τ_arc s)))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ (c (τ_arc s)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (fun σ => c (τ_arc σ)) s 1)) = _
    rw [hstep, mfderiv_eq_fderiv]
    have hd_cτ : HasDerivAt (fun σ => c (τ_arc σ)) ((v (τ_arc s))⁻¹ • deriv c (τ_arc s)) s :=
      (hc_sm.differentiable (by simp) (τ_arc s)).hasDerivAt.scomp s (hτ_deriv s)
    have hfd1 : fderiv ℝ (fun σ => c (τ_arc σ)) s 1 = (v (τ_arc s))⁻¹ • deriv c (τ_arc s) := by
      simpa using congrArg (fun L => L (1 : ℝ)) hd_cτ.hasFDerivAt.fderiv
    change coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) (c (τ_arc s))
      (fderiv ℝ (fun σ => c (τ_arc σ)) s 1)) = _
    rw [hfd1, map_smul, map_smul, hE₁_eq (τ_arc s)]
  -- Pushforward of normal `dY (ν s).snd = (nW (τ s))⁻¹ • W_euc (τ s)`.
  have hsnd_euc (s : ℝ) :
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ν s).proj (ν s).snd =
        (nW (τ_arc s))⁻¹ • W_euc (τ_arc s) := by
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Ψ (c (τ_arc s)))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ (c (τ_arc s)) (w_unit (τ_arc s))) = _
    rw [hchain_Y (c (τ_arc s)) (hc_W (τ_arc s))]
    dsimp only [w_unit]
    rw [map_smul, map_smul, hWeuc_eq (τ_arc s)]
  -- Verify `AlmostFlatNormalCurve g ν`.
  have hcurve : AlmostFlatNormalCurve g ν := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν`
      intro s
      have hsec : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞
          (fun σ => (TotalSpace.mk' ℂ (c (τ_arc σ)) (w_unit (τ_arc σ)) : TangentBundle 𝓘(ℝ,ℂ) ℂ)) s := by
        rw [contMDiffAt_totalSpace]
        refine ⟨(hc_sm.comp hτ_sm).contMDiff.contMDiffAt, ?_⟩
        have htriv : (fun σ => (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ)) (c (τ_arc s))
            (TotalSpace.mk' ℂ (c (τ_arc σ)) (w_unit (τ_arc σ)))).2) = fun σ => w_unit (τ_arc σ) :=
          funext fun σ => by simp
        rw [htriv]
        exact (hw_unit_sm.comp hτ_sm).contMDiff.contMDiffAt
      have htm : ContMDiffAt 𝓘(ℝ,ℂ).tangent 𝓘(ℝ,ℂ).tangent ∞
          (tangentMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ)
          (TotalSpace.mk' ℂ (c (τ_arc s)) (w_unit (τ_arc s)) : TangentBundle 𝓘(ℝ,ℂ) ℂ) :=
        (hΨ_sm (c (τ_arc s)) (hc_W (τ_arc s))).contMDiffAt_tangentMap le_rfl
      exact htm.comp s hsec
    · intro s
      rw [← isometric, hvel_euc s]
      change inner ℝ ((v (τ_arc s))⁻¹ • E₁ (τ_arc s)) ((v (τ_arc s))⁻¹ • E₁ (τ_arc s)) = 1
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hv_pos : 0 < v (τ_arc s) := lt_of_lt_of_le (half_pos hρ) (hE₁_ge (τ_arc s))
      change (v (τ_arc s))⁻¹ * ((v (τ_arc s))⁻¹ * (v (τ_arc s)) ^ 2) = 1
      field_simp [hv_pos.ne']
    · intro s
      rw [← isometric, hsnd_euc s]
      change inner ℝ ((nW (τ_arc s))⁻¹ • W_euc (τ_arc s)) ((nW (τ_arc s))⁻¹ • W_euc (τ_arc s)) = 1
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hn_pos : 0 < nW (τ_arc s) := lt_of_lt_of_le (half_pos hρ) (hWeuc_ge (τ_arc s))
      change (nW (τ_arc s))⁻¹ * ((nW (τ_arc s))⁻¹ * (nW (τ_arc s)) ^ 2) = 1
      field_simp [hn_pos.ne']
    · intro s
      rw [← isometric, hvel_euc s, hsnd_euc s]
      change inner ℝ ((v (τ_arc s))⁻¹ • E₁ (τ_arc s)) ((nW (τ_arc s))⁻¹ • W_euc (τ_arc s)) = 0
      rw [real_inner_smul_left, real_inner_smul_right, hWeuc_orth (τ_arc s), mul_zero, mul_zero]
  -- On `s ∈ Icc 0 (L T)`, we have `τ_arc s ∈ Icc 0 T` and `ρ_γ ≤ v t ≤ 2 * ρ_γ` on `Icc 0 T`!
  have hτ_in_seg : ∀ s ∈ Icc (0 : ℝ) (L T), τ_arc s ∈ Icc (0 : ℝ) T := fun s hs =>
    ⟨by rw [← hτ_zero]; exact hτ_strict.monotone hs.1,
     by rw [← hτL T]; exact hτ_strict.monotone hs.2⟩
  have hv_bounds : ∀ t ∈ Icc (0 : ℝ) T, ρ_γ ≤ v t ∧ v t ≤ 2 * ρ_γ := by
    intro t ht
    have hv_lo : ρ_γ ≤ v t := by
      dsimp only [v]; rw [hE₁_eq t]
      have h1 := hhoriz_norm t (deriv c t)
      rw [hc_unit t, mul_one] at h1
      have hre : (c t).re = Real.log ρ_γ := by rw [hc_seg t ht]; simp
      rw [hre, Real.exp_log hρ] at h1
      exact h1
    have hv_hi : v t ≤ 2 * ρ_γ := by
      have ht_open : t ∈ Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hc_ev : c =ᶠ[𝓝 t] fun r => (Real.log ρ_γ : ℂ) + ((θ₀ + r : ℝ) : ℂ) * I := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_open] with r hr; exact hc_seg_open r hr
      have hdc : deriv c t = I := by
        rw [hc_ev.deriv_eq]
        have hd : HasDerivAt (fun r : ℝ => (Real.log ρ_γ : ℂ) + ((θ₀ + r : ℝ) : ℂ) * I) I t := by
          have h1 : HasDerivAt (fun r : ℝ => θ₀ + r) 1 t := by simpa using (hasDerivAt_id t).const_add θ₀
          simpa [one_mul] using (h1.ofReal_comp.mul_const I).const_add (Real.log ρ_γ : ℂ)
        exact hd.deriv
      have hct : c t = (Real.log ρ_γ : ℂ) + ((θ₀ + t : ℝ) : ℂ) * I := hc_seg t ht
      dsimp only [v]; rw [hE₁_eq t, hct, hdc]
      exact cm1_circle_speed_le_two_mul hρ hτ0 hτ
        ((mg.smooth _ (hct ▸ hc_reg t)).differentiableAt (by simp))
        (mg.gradient _ (hct ▸ hc_reg t))
    exact ⟨hv_lo, hv_hi⟩
  have hspeed_int : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ L T →
      ρ_γ * (τ_arc s₂ - τ_arc s₁) ≤ s₂ - s₁ ∧ s₂ - s₁ ≤ 2 * ρ_γ * (τ_arc s₂ - τ_arc s₁) := by
    intro s₁ s₂ hs₁ h12 hs₂
    have ht1 : τ_arc s₁ ∈ Icc (0 : ℝ) T := hτ_in_seg s₁ ⟨hs₁, h12.trans hs₂⟩
    have ht2 : τ_arc s₂ ∈ Icc (0 : ℝ) T := hτ_in_seg s₂ ⟨hs₁.trans h12, hs₂⟩
    have ht12 : τ_arc s₁ ≤ τ_arc s₂ := hτ_strict.monotone h12
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hL_deriv x)
      (hv_sm.continuous.intervalIntegrable (τ_arc s₁) (τ_arc s₂))
    rw [hLτ s₂, hLτ s₁] at hftc
    have hlo := intervalIntegral.integral_mono_on ht12 (intervalIntegrable_const (μ := volume))
      (hv_sm.continuous.intervalIntegrable (τ_arc s₁) (τ_arc s₂))
      (fun t ht => (hv_bounds t ⟨ht1.1.trans ht.1, ht.2.trans ht2.2⟩).1)
    have hhi := intervalIntegral.integral_mono_on ht12
      (hv_sm.continuous.intervalIntegrable (τ_arc s₁) (τ_arc s₂))
      (intervalIntegrable_const (μ := volume))
      (fun t ht => (hv_bounds t ⟨ht1.1.trans ht.1, ht.2.trans ht2.2⟩).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hlo hhi
    exact ⟨by linarith only [hlo, hftc], by linarith only [hhi, hftc]⟩
  have hcurv_and_rad : ∀ s ∈ Icc (0 : ℝ) (L T),
      (1 / (2 * ρ_γ) ≤ almostFlatGeodesicCurvature Y ν s ∧
        almostFlatGeodesicCurvature Y ν s ≤ 2 / ρ_γ) ∧
      0 < (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ν s).proj
          (ν s).snd).ofLp 0 * Real.cos (θ₀ + τ_arc s) +
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (ν s).proj
          (ν s).snd).ofLp 1 * Real.sin (θ₀ + τ_arc s) := by
    intro s hs
    have hts : τ_arc s ∈ Icc (0 : ℝ) T := hτ_in_seg s hs
    set t₀ : ℝ := τ_arc s with ht₀_def
    have ht₀_open : t₀ ∈ Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [hts.1], by linarith [hts.2]⟩
    -- Locally around `t₀`, `c(t) = log ρ_γ + (θ₀ + t) * I`, so `deriv c t₀ = I` and `-I * deriv c t₀ = 1`!
    have hc_ev : c =ᶠ[𝓝 t₀] fun t => (Real.log ρ_γ : ℂ) + ((θ₀ + t : ℝ) : ℂ) * I := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀_open] with t ht
      exact hc_seg_open t ht
    have hdc_t₀ : deriv c t₀ = I := by
      rw [hc_ev.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ => (Real.log ρ_γ : ℂ) + ((θ₀ + t : ℝ) : ℂ) * I) I t₀ := by
        have h1 : HasDerivAt (fun t : ℝ => θ₀ + t) 1 t₀ := by
          simpa using (hasDerivAt_id t₀).const_add θ₀
        have h2 := h1.ofReal_comp.mul_const I
        simpa [one_mul] using h2.const_add (Real.log ρ_γ : ℂ)
      exact hd.deriv
    have hrot_t₀ : -I * deriv c t₀ = 1 := by
      rw [hdc_t₀, neg_mul, Complex.I_mul_I, neg_neg]
    -- Second derivative of `σ ↦ Y (ν σ).proj = Γ (τ_arc σ)` at `s` via chain rule!
    have hproj_eq : (fun σ => Y (ν σ).proj) = fun σ => Γ (τ_arc σ) := funext fun σ => hΓ_eq (τ_arc σ)
    have hcoord_d2 : coordinateToEuclidean (deriv (deriv (fun σ => Y (ν σ).proj)) s) =
        deriv (deriv (fun σ => Γ_euc (τ_arc σ))) s := by
      rw [hproj_eq]
      have h1 : ∀ σ, deriv (fun r => Γ_euc (τ_arc r)) σ =
          coordinateToEuclidean (deriv (fun r => Γ (τ_arc r)) σ) := fun σ => by
        have hdiff : DifferentiableAt ℝ (fun r => Γ (τ_arc r)) σ :=
          (hΓ_sm.comp hτ_sm).differentiable (by simp) σ
        exact (coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt σ hdiff.hasDerivAt).deriv
      have hd1_sm : DifferentiableAt ℝ (fun r => deriv (fun r' => Γ (τ_arc r')) r) s :=
        (contDiff_deriv_infty (hΓ_sm.comp hτ_sm)).differentiable (by simp) s
      have h2 : deriv (fun σ => coordinateToEuclidean (deriv (fun r => Γ (τ_arc r)) σ)) s =
          coordinateToEuclidean (deriv (deriv (fun r => Γ (τ_arc r))) s) :=
        (coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt s hd1_sm.hasDerivAt).deriv
      rw [← h2]
      exact congrArg (fun f => deriv f s) (funext h1).symm
    have hchain_d2 : deriv (deriv (fun σ => Γ_euc (τ_arc σ))) s =
        (v t₀)⁻¹ ^ 2 • deriv E₁ t₀ + deriv (fun σ => (v (τ_arc σ))⁻¹) s • E₁ t₀ := by
      have hd1 : deriv (fun r => Γ_euc (τ_arc r)) =
          fun σ => (v (τ_arc σ))⁻¹ • E₁ (τ_arc σ) := funext fun σ => by
        have h1 := (hΓ_euc_sm.differentiable (by simp) (τ_arc σ)).hasDerivAt.scomp σ (hτ_deriv σ)
        exact h1.deriv
      rw [hd1]
      have hinv_sm : DifferentiableAt ℝ (fun σ => (v (τ_arc σ))⁻¹) s :=
        ((hv_sm.comp hτ_sm).inv fun σ => (lt_of_lt_of_le (half_pos hρ) (hE₁_ge (τ_arc σ))).ne').differentiable (by simp) s
      have hE_comp : HasDerivAt (fun σ => E₁ (τ_arc σ)) ((v t₀)⁻¹ • deriv E₁ t₀) s :=
        (hE₁_sm.differentiable (by simp) t₀).hasDerivAt.scomp s (hτ_deriv s)
      have hprod := hinv_sm.hasDerivAt.smul hE_comp
      change deriv ((fun σ => (v (τ_arc σ))⁻¹) • (fun σ => E₁ (τ_arc σ))) s = _
      rw [hprod.deriv, smul_smul, ← sq, add_comm]
    -- Substitute into `almostFlatGeodesicCurvature`: the `E₁ t₀` term vanishes by orthogonality!
    have hkg_formula : almostFlatGeodesicCurvature Y ν s =
        -(inner ℝ (deriv E₁ t₀) (W_euc t₀)) / (v t₀ ^ 2 * nW t₀) := by
      unfold almostFlatGeodesicCurvature
      rw [hcoord_d2, hchain_d2, hsnd_euc s]
      change -inner ℝ ((v t₀)⁻¹ ^ 2 • deriv E₁ t₀ + deriv (fun σ => (v (τ_arc σ))⁻¹) s • E₁ t₀)
          ((nW t₀)⁻¹ • W_euc t₀) = _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, hWeuc_orth t₀]
      simp only [mul_zero, add_zero]
      have hv_pos : 0 < v t₀ := lt_of_lt_of_le (half_pos hρ) (hE₁_ge t₀)
      have hn_pos : 0 < nW t₀ := lt_of_lt_of_le (half_pos hρ) (hWeuc_ge t₀)
      field_simp [hv_pos.ne', hn_pos.ne']
    -- Now explicitly evaluate `E₁ t₀`, `E₂ t₀`, `deriv E₁ t₀`, and `W_euc t₀`!
    set w₀ : ℂ := (Real.log ρ_γ : ℂ) + ((θ₀ + t₀ : ℝ) : ℂ) * I with hw₀_def
    have hct₀ : c t₀ = w₀ := hc_seg t₀ hts
    have hexp_w₀_re : (Complex.exp w₀).re = ρ_γ * Real.cos (θ₀ + t₀) := by
      rw [hw₀_def, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hexp_w₀_im : (Complex.exp w₀).im = ρ_γ * Real.sin (θ₀ + t₀) := by
      rw [hw₀_def, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    set u_θ : ℝ := fderiv ℝ u w₀ I
    set u_ρ : ℝ := fderiv ℝ u w₀ 1
    set u_θθ : ℝ := deriv (deriv (fun t : ℝ => u (w₀ + (t : ℂ) * I))) 0
    have hdu₀ : DifferentiableAt ℝ u w₀ := (mg.smooth w₀ (hct₀ ▸ hc_reg t₀)).differentiableAt (by simp)
    have hE₁_coords : E₁ t₀ = coordinateToEuclidean ![-ρ_γ * Real.sin (θ₀ + t₀), ρ_γ * Real.cos (θ₀ + t₀), u_θ] := by
      rw [hE₁_eq t₀, hct₀, hdc_t₀, logarithmicGraph_fderiv hdu₀ I]
      congr 1; ext j; fin_cases j
      · simp [Complex.mul_re, hexp_w₀_im]
      · simp [Complex.mul_im, hexp_w₀_re]
      · rfl
    have hE₂_coords : E₂ t₀ = coordinateToEuclidean ![ρ_γ * Real.cos (θ₀ + t₀), ρ_γ * Real.sin (θ₀ + t₀), u_ρ] := by
      dsimp only [E₂]
      rw [hct₀, hrot_t₀, logarithmicGraph_fderiv hdu₀ 1]
      congr 1; ext j; fin_cases j
      · simp [hexp_w₀_re]
      · simp [hexp_w₀_im]
      · rfl
    have hdE₁_coords : deriv E₁ t₀ =
        coordinateToEuclidean ![-ρ_γ * Real.cos (θ₀ + t₀), -ρ_γ * Real.sin (θ₀ + t₀), u_θθ] := by
      -- On `𝓝 t₀`, `Γ_euc t = coordinateToEuclidean ![ρ_γ cos(θ₀ + t), ρ_γ sin(θ₀ + t), u(w₀ + (t - t₀) I)]`.
      have hΓ_ev : Γ =ᶠ[𝓝 t₀] fun t =>
          ![ρ_γ * Real.cos (θ₀ + t), ρ_γ * Real.sin (θ₀ + t), u (w₀ + ((t - t₀ : ℝ) : ℂ) * I)] := by
        filter_upwards [isOpen_Ioo.mem_nhds ht₀_open] with t ht
        dsimp only [Γ]; rw [hc_seg_open t ht]
        have harg : (Real.log ρ_γ : ℂ) + ((θ₀ + t : ℝ) : ℂ) * I = w₀ + ((t - t₀ : ℝ) : ℂ) * I := by
          rw [hw₀_def]; push_cast; ring
        ext j; fin_cases j
        · change (Complex.exp ((Real.log ρ_γ : ℂ) + ((θ₀ + t : ℝ) : ℂ) * I)).re = ρ_γ * Real.cos (θ₀ + t)
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ,
            Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        · change (Complex.exp ((Real.log ρ_γ : ℂ) + ((θ₀ + t : ℝ) : ℂ) * I)).im = ρ_γ * Real.sin (θ₀ + t)
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ,
            Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        · change u ((Real.log ρ_γ : ℂ) + ((θ₀ + t : ℝ) : ℂ) * I) = u (w₀ + ((t - t₀ : ℝ) : ℂ) * I)
          rw [harg]
      have hΓ_d2_eq : deriv (deriv Γ) t₀ =
          ![-ρ_γ * Real.cos (θ₀ + t₀), -ρ_γ * Real.sin (θ₀ + t₀), u_θθ] := by
        rw [(hΓ_ev.deriv).deriv_eq]
        -- Coordinate-wise derivative of `Fin 3 → ℝ`.
        have hpi : ∀ (f : ℝ → Fin 3 → ℝ) (x : ℝ), (∀ j, DifferentiableAt ℝ (fun r => f r j) x) →
            ∀ j, deriv f x j = deriv (fun r => f r j) x := fun f x hf j => by
          have h1 := hasDerivAt_pi.mpr (fun i => (hf i).hasDerivAt)
          rw [h1.deriv]
        have hcos_d1 : ∀ t, HasDerivAt (fun r => ρ_γ * Real.cos (θ₀ + r)) (-ρ_γ * Real.sin (θ₀ + t)) t := fun t => by
          have hadd : HasDerivAt (fun r : ℝ => θ₀ + r) 1 t := (hasDerivAt_id' t).const_add θ₀
          exact (((Real.hasDerivAt_cos (θ₀ + t)).comp t hadd).const_mul ρ_γ).congr_deriv (by ring)
        have hcos_d2 : HasDerivAt (fun r => -ρ_γ * Real.sin (θ₀ + r)) (-ρ_γ * Real.cos (θ₀ + t₀)) t₀ := by
          have hadd : HasDerivAt (fun r : ℝ => θ₀ + r) 1 t₀ := (hasDerivAt_id' t₀).const_add θ₀
          exact (((Real.hasDerivAt_sin (θ₀ + t₀)).comp t₀ hadd).const_mul (-ρ_γ)).congr_deriv (by ring)
        have hsin_d1 : ∀ t, HasDerivAt (fun r => ρ_γ * Real.sin (θ₀ + r)) (ρ_γ * Real.cos (θ₀ + t)) t := fun t => by
          have hadd : HasDerivAt (fun r : ℝ => θ₀ + r) 1 t := (hasDerivAt_id' t).const_add θ₀
          exact (((Real.hasDerivAt_sin (θ₀ + t)).comp t hadd).const_mul ρ_γ).congr_deriv (by ring)
        have hsin_d2 : HasDerivAt (fun r => ρ_γ * Real.cos (θ₀ + r)) (-ρ_γ * Real.sin (θ₀ + t₀)) t₀ := by
          have hadd : HasDerivAt (fun r : ℝ => θ₀ + r) 1 t₀ := (hasDerivAt_id' t₀).const_add θ₀
          exact (((Real.hasDerivAt_cos (θ₀ + t₀)).comp t₀ hadd).const_mul ρ_γ).congr_deriv (by ring)
        have hu_sm : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), ContDiffAt ℝ ∞ (fun r : ℝ => u (w₀ + ((r - t₀ : ℝ) : ℂ) * I)) t := by
          intro t ht
          have harg : w₀ + ((t - t₀ : ℝ) : ℂ) * I = c t := by
            rw [hc_seg_open t ht, hw₀_def]; push_cast; ring
          have hu_at : ContDiffAt ℝ ∞ u (w₀ + ((t - t₀ : ℝ) : ℂ) * I) := by
            rw [harg]; exact mg.smooth (c t) (hc_reg t)
          have hlin : ContDiff ℝ ∞ (fun r : ℝ => w₀ + ((r - t₀ : ℝ) : ℂ) * I) :=
            contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_const)
          exact hu_at.comp t hlin.contDiffAt
        have hd1_ev : deriv (fun t => ![ρ_γ * Real.cos (θ₀ + t), ρ_γ * Real.sin (θ₀ + t),
            u (w₀ + ((t - t₀ : ℝ) : ℂ) * I)]) =ᶠ[𝓝 t₀]
            fun t => ![-ρ_γ * Real.sin (θ₀ + t), ρ_γ * Real.cos (θ₀ + t),
              deriv (fun r => u (w₀ + ((r - t₀ : ℝ) : ℂ) * I)) t] := by
          filter_upwards [isOpen_Ioo.mem_nhds ht₀_open] with t ht
          have hdiff_all : ∀ i : Fin 3, DifferentiableAt ℝ (fun r =>
              ![ρ_γ * Real.cos (θ₀ + r), ρ_γ * Real.sin (θ₀ + r),
                u (w₀ + ((r - t₀ : ℝ) : ℂ) * I)] i) t := fun i => by
            fin_cases i
            · exact (hcos_d1 t).differentiableAt
            · exact (hsin_d1 t).differentiableAt
            · exact (hu_sm t ht).differentiableAt (by simp)
          ext j
          rw [hpi _ t hdiff_all j]
          fin_cases j
          · exact (hcos_d1 t).deriv
          · exact (hsin_d1 t).deriv
          · rfl
        rw [hd1_ev.deriv_eq]
        have hu_d2_diff : DifferentiableAt ℝ (fun r => deriv (fun r' => u (w₀ + ((r' - t₀ : ℝ) : ℂ) * I)) r) t₀ := by
          have hev_du : (fun r => deriv (fun r' => u (w₀ + ((r' - t₀ : ℝ) : ℂ) * I)) r) =ᶠ[𝓝 t₀]
              fun r => fderiv ℝ u (w₀ + ((r - t₀ : ℝ) : ℂ) * I) I := by
            filter_upwards [isOpen_Ioo.mem_nhds ht₀_open] with r hr
            have harg : w₀ + ((r - t₀ : ℝ) : ℂ) * I = c r := by
              rw [hc_seg_open r hr, hw₀_def]; push_cast; ring
            have hdu : DifferentiableAt ℝ u (w₀ + ((r - t₀ : ℝ) : ℂ) * I) :=
              (harg ▸ mg.smooth (c r) (hc_reg r)).differentiableAt (by simp)
            have hlin : HasDerivAt (fun r' : ℝ => w₀ + ((r' - t₀ : ℝ) : ℂ) * I) I r := by
              have h1 : HasDerivAt (fun r' : ℝ => r' - t₀) 1 r := (hasDerivAt_id r).sub_const t₀
              simpa [one_mul] using (h1.ofReal_comp.mul_const I).const_add w₀
            exact (hdu.hasFDerivAt.comp_hasDerivAt r hlin).deriv
          have hfd_sm : ContDiffAt ℝ 1 (fderiv ℝ u) w₀ :=
            ((mg.smooth w₀ (hct₀ ▸ hc_reg t₀)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 1) (by norm_num)
          have hlin_sm : ContDiffAt ℝ 1 (fun r : ℝ => w₀ + ((r - t₀ : ℝ) : ℂ) * I) t₀ :=
            (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_const)).contDiffAt.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
          have hval0 : w₀ + ((t₀ - t₀ : ℝ) : ℂ) * I = w₀ := by simp
          have hcomp_sm : ContDiffAt ℝ 1 (fun r => fderiv ℝ u (w₀ + ((r - t₀ : ℝ) : ℂ) * I) I) t₀ :=
            ((hval0 ▸ hfd_sm).comp t₀ hlin_sm).clm_apply contDiffAt_const
          exact (hcomp_sm.differentiableAt one_ne_zero).congr_of_eventuallyEq hev_du
        have hdiff_d2 : ∀ i : Fin 3, DifferentiableAt ℝ (fun r =>
            ![-ρ_γ * Real.sin (θ₀ + r), ρ_γ * Real.cos (θ₀ + r),
              deriv (fun r' => u (w₀ + ((r' - t₀ : ℝ) : ℂ) * I)) r] i) t₀ := fun i => by
          fin_cases i
          · exact hcos_d2.differentiableAt
          · exact hsin_d2.differentiableAt
          · exact hu_d2_diff
        ext j
        rw [hpi _ t₀ hdiff_d2 j]
        fin_cases j
        · exact hcos_d2.deriv
        · exact hsin_d2.deriv
        · -- Shift `r ↦ r + t₀` relates `deriv (deriv (fun r => u (w₀ + (r - t₀) I))) t₀` to `u_θθ`!
          let g_u : ℝ → ℝ := fun q => u (w₀ + (q : ℂ) * I)
          have hshift1 : ∀ r : ℝ, deriv (fun r' : ℝ => g_u (r' - t₀)) r = deriv g_u (r - t₀) := fun r =>
            deriv_comp_sub_const g_u t₀ r
          have hshift2 : deriv (fun r : ℝ => deriv (fun r' : ℝ => g_u (r' - t₀)) r) t₀ =
              deriv (deriv g_u) (t₀ - t₀) := by
            rw [show (fun r : ℝ => deriv (fun r' : ℝ => g_u (r' - t₀)) r) =
                fun r : ℝ => deriv g_u (r - t₀) from funext hshift1]
            exact deriv_comp_sub_const (deriv g_u) t₀ t₀
          simpa [g_u, sub_self, u_θθ] using hshift2
      have hd1_euc : E₁ = coordinateToEuclidean ∘ deriv Γ := funext fun t =>
        (coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt t (hΓ_sm.differentiable (by simp) t).hasDerivAt).deriv
      rw [hd1_euc,
        (coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt t₀ ((contDiff_deriv_infty hΓ_sm).differentiable (by simp) t₀).hasDerivAt).deriv,
        hΓ_d2_eq]
    -- Exact inner-product identities from coordinates!
    have hcs : Real.cos (θ₀ + t₀) ^ 2 + Real.sin (θ₀ + t₀) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ₀ + t₀)
    have hE1_sq : v t₀ ^ 2 = ρ_γ ^ 2 + u_θ ^ 2 := by
      dsimp only [v]; rw [← real_inner_self_eq_norm_sq, hE₁_coords, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith only [hcs]
    have hE2_sq : inner ℝ (E₂ t₀) (E₂ t₀) = ρ_γ ^ 2 + u_ρ ^ 2 := by
      rw [hE₂_coords, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith only [hcs]
    have hE21 : inner ℝ (E₂ t₀) (E₁ t₀) = u_ρ * u_θ := by
      rw [hE₂_coords, hE₁_coords, coordinateToEuclidean_apply, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hdE1_E1 : inner ℝ (deriv E₁ t₀) (E₁ t₀) = u_θθ * u_θ := by
      rw [hdE₁_coords, hE₁_coords, coordinateToEuclidean_apply, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hdE1_E2 : inner ℝ (deriv E₁ t₀) (E₂ t₀) = -(ρ_γ ^ 2) + u_θθ * u_ρ := by
      rw [hdE₁_coords, hE₂_coords, coordinateToEuclidean_apply, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith only [hcs]
    -- Slope bounds `|u_θ| ≤ τ ρ_γ`, `|u_ρ| ≤ τ ρ_γ`, and `|u_θθ| ≤ 7169 τ ρ_γ`!
    have hgrad₀ := mg.gradient w₀ (hct₀ ▸ hc_reg t₀)
    have hexp2 : Real.exp (2 * w₀.re) = ρ_γ ^ 2 := by
      rw [show w₀.re = Real.log ρ_γ by simp [hw₀_def], show 2 * Real.log ρ_γ = Real.log ρ_γ + Real.log ρ_γ by ring,
        Real.exp_add, Real.exp_log hρ, sq]
    rw [hexp2] at hgrad₀
    have huθ_abs : |u_θ| ≤ τ * ρ_γ :=
      abs_le_of_sq_le_sq (by nlinarith only [hgrad₀, sq_nonneg u_ρ]) (by positivity)
    have huρ_abs : |u_ρ| ≤ τ * ρ_γ :=
      abs_le_of_sq_le_sq (by nlinarith only [hgrad₀, sq_nonneg u_θ]) (by positivity)
    have hball_w₀ : ball w₀ 1 ⊆ almostFlatLogRegion r₂ R₂ α N :=
      cm1_circle_ball_subset_region hr₂ hρ hρ_lo hρ_hi hθ_lo hθ_hi hts
    have huθθ_abs : |u_θθ| ≤ 7169 * τ * ρ_γ :=
      cm1_log_angular_second_deriv_bound hτ0 hτ mg.smooth mg.minimal mg.gradient hρ hball_w₀
    -- Compute `nW t₀ ^ 2` and `-(inner ℝ (deriv E₁ t₀) (W_euc t₀))`!
    have hv_pos : 0 < v t₀ := lt_of_lt_of_le (half_pos hρ) (hE₁_ge t₀)
    have hn_pos : 0 < nW t₀ := lt_of_lt_of_le (half_pos hρ) (hWeuc_ge t₀)
    have hE1_in : inner ℝ (E₁ t₀) (E₁ t₀) = v t₀ ^ 2 := real_inner_self_eq_norm_sq _
    have hnW_sq : nW t₀ ^ 2 = ρ_γ ^ 2 + ρ_γ ^ 2 * u_ρ ^ 2 / v t₀ ^ 2 := by
      dsimp only [nW, W_euc, a_gs]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (E₂ t₀) (E₁ t₀), hE1_in, hE2_sq, hE21]
      field_simp [hv_pos.ne']
      rw [hE1_sq]; ring
    have hnum_eq : -(inner ℝ (deriv E₁ t₀) (W_euc t₀)) =
        ρ_γ ^ 2 - u_θθ * u_ρ * (ρ_γ ^ 2 / v t₀ ^ 2) := by
      dsimp only [W_euc, a_gs]
      rw [inner_sub_right, real_inner_smul_right, hE1_in, hdE1_E2, hdE1_E1, hE21]
      field_simp [hv_pos.ne']
      rw [hE1_sq]; ring
    rw [hkg_formula]
    refine ⟨cm1_circle_curv_algebra hρ hτ0 hτ hv_pos hn_pos hE1_sq hnW_sq hnum_eq huθ_abs huρ_abs huθθ_abs, ?_⟩
    · -- Outward radial component of `dY (ν s).snd = (nW t₀)⁻¹ • (E₂ t₀ - a_gs t₀ • E₁ t₀)` is `ρ_γ / nW t₀ > 0`!
      rw [hsnd_euc s]
      change ((nW t₀)⁻¹ • (E₂ t₀ - a_gs t₀ • E₁ t₀)).ofLp 0 * Real.cos (θ₀ + t₀) +
        ((nW t₀)⁻¹ • (E₂ t₀ - a_gs t₀ • E₁ t₀)).ofLp 1 * Real.sin (θ₀ + t₀) > 0
      rw [hE₁_coords, hE₂_coords]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, coordinateToEuclidean_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have htrig : ((nW t₀)⁻¹ * (ρ_γ * Real.cos (θ₀ + t₀) - a_gs t₀ * (-ρ_γ * Real.sin (θ₀ + t₀)))) *
            Real.cos (θ₀ + t₀) +
          ((nW t₀)⁻¹ * (ρ_γ * Real.sin (θ₀ + t₀) - a_gs t₀ * (ρ_γ * Real.cos (θ₀ + t₀)))) *
            Real.sin (θ₀ + t₀) = (nW t₀)⁻¹ * ρ_γ * (Real.cos (θ₀ + t₀) ^ 2 + Real.sin (θ₀ + t₀) ^ 2) := by
        ring
      rw [htrig, Real.cos_sq_add_sin_sq, mul_one]
      exact mul_pos (inv_pos.mpr hn_pos) hρ
  exact ⟨ν, τ_arc, L T, hcurve, fun s => ⟨c (τ_arc s), hc_W (τ_arc s), rfl⟩,
    hτ_strict, hτ_sm.continuous, hτ_zero, hτL T, hspeed_int,
    fun s hs => by change Ψ (c (τ_arc s)) = _; rw [hc_seg (τ_arc s) (hτ_in_seg s hs)],
    fun s hs => (hcurv_and_rad s hs).1,
    fun s hs => (hcurv_and_rad s hs).2⟩

/-- **Unit-speed circle `AlmostFlatNormalCurve` on a horizontal `AlmostFlatMultigraph`**:
produces a globally smooth `AlmostFlatNormalCurve g ν` inside `Ψ '' almostFlatLogRegion (ρ_γ/2) (2ρ_γ) α N`
whose `[0, ρ_γ * T]` segment traces the circle `r = ρ_γ` with geodesic curvature in
`[1 / (2 * ρ_γ), 2 / ρ_γ]` (feeding directly into `spacer_corII31_barrier_walls_from_corII123`). -/
theorem cm1_circle_arclength_normal_curve
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {Ψ : ℂ → M} {u : ℂ → ℝ} {r₂ R₂ α : ℝ} {N : ℕ} {τ : ℝ}
    (mg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r₂ R₂ α N τ)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 1000)
    {ρ_γ θ₀ T : ℝ} (hr₂ : 0 < r₂) (hρ_lo : r₂ < ρ_γ / 3) (hρ_hi : 3 * ρ_γ < R₂)
    (hT : 0 < T) (hθ_lo : α + 2 < θ₀) (hθ_hi : θ₀ + T + 2 < α + 2 * Real.pi * (N : ℝ)) :
    ∃ ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M,
      AlmostFlatNormalCurve g ν ∧
      (∀ s, (ν s).proj ∈ Ψ '' almostFlatLogRegion (ρ_γ / 2) (2 * ρ_γ) α N) ∧
      (∀ s ∈ Icc (0 : ℝ) (ρ_γ * T),
        ∃ θ ∈ Icc θ₀ (θ₀ + T), (ν s).proj = Ψ ((Real.log ρ_γ : ℂ) + (θ : ℂ) * I)) ∧
      (∀ s ∈ Icc (0 : ℝ) (ρ_γ * T),
        1 / (2 * ρ_γ) ≤ almostFlatGeodesicCurvature Y ν s ∧
        almostFlatGeodesicCurvature Y ν s ≤ 2 / ρ_γ) := by
  obtain ⟨ν, τ_arc, s_end, hcurve, hproj, hstrict, _, h0, hend, hspeed, hseg, hcurv, _⟩ :=
    cm1_circle_arclength_normal_curve_full g smooth isometric regular mg hτ0 hτ hr₂ hρ_lo hρ_hi
      hT hθ_lo hθ_hi
  have hs_end_ge : ρ_γ * T ≤ s_end := by
    have h0le : 0 ≤ s_end := by
      by_contra hlt; push Not at hlt
      have := hstrict hlt; rw [h0, hend] at this; linarith
    have h1 := (hspeed 0 s_end le_rfl h0le le_rfl).1
    rw [h0, hend, sub_zero, sub_zero] at h1
    exact h1
  refine ⟨ν, hcurve, hproj, ?_, fun s hs => hcurv s ⟨hs.1, hs.2.trans hs_end_ge⟩⟩
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) s_end := ⟨hs.1, hs.2.trans hs_end_ge⟩
  refine ⟨θ₀ + τ_arc s, ⟨?_, ?_⟩, hseg s hs'⟩
  · have := hstrict.monotone hs'.1; rw [h0] at this; linarith
  · have := hstrict.monotone hs'.2; rw [hend] at this; linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_circle_arclength_normal_curve_full
#print axioms TwoAxisHelicoid.cm1_circle_arclength_normal_curve
