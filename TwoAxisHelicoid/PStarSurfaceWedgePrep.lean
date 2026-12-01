import TwoAxisHelicoid.PStarSurfaceGeodesics
import TwoAxisHelicoid.ThinSlabConformalDisk

/-!
# Surface Bridge Module 3B-3B0: Wedge Constants, Height/Distance Bounds & Angle Splitting

Provides the reusable constants and geometric helper lemmas for Module 3B (`PStarSurfaceWedgeRays`
and `PStarSurfaceWedgeArea`):

1. Uniform core/anchor radii `pstarWedgeLam`, `pstarWedgeR0Fac`, `pstarWedgeRin`, `pstarWedgeR1`,
   `pstarWedgeTMin`, `pstarWedgeRlocFac` depending ONLY on `(N, ε, C₁)` (completely independent of
   `M_sh, C_target, t, s`).
2. Sharp height bound `pstar_wedge_graphs_height_le` (`|u w| ≤ 3 * s + ε * e^{w.re}` on both
   `g.Ψ` and `oh.Ψ₂`).
3. Anchor-to-point intrinsic distance bound `pstar_wedge_graph_dist_bound` on any
   `AlmostFlatMultigraph`.
4. Exact two-direction polar-wedge angle splitting `pstar_two_directions_wedge_split`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgePrep

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Uniform Constants for the Two-Ray Wedge Setup -/

/-- Turning-threshold multiplier `λ(N, ε) ≥ max (pstarFourthRootRatio C_curv) 32`. -/
def pstarWedgeLam (N : ℕ) (ε : ℝ) : ℝ :=
  max (pstarFourthRootRatio (pstarInterleavedCurvConst N ε)) 32

/-- Inner UTS base radius factor `e^{utsGrowthSheets + 2}`. -/
def pstarWedgeR0Fac : ℝ := Real.exp (utsGrowthSheets + 2)

/-- Uniform anchor radius `R_in(N, ε, C₁)` bounding `d_Σ(y, Ψ w)` for ALL `w ∈ S₁_all ∪ S₂_all`
with `e^{w.re} ≤ 4 λ R₀`, and satisfying `2 * pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor ≤ R_in`. -/
def pstarWedgeRin (N : ℕ) (ε C₁ : ℝ) : ℝ :=
  2 * pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 16 * Real.pi * (N : ℝ) +
    16 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200

/-- Core radius `R₁(N, ε, C₁) := R_in + 4` exported by `ThinSlabPStarData`. -/
def pstarWedgeR1 (N : ℕ) (ε C₁ : ℝ) : ℝ := pstarWedgeRin N ε C₁ + 4

/-- Minimum scale `t / s` for the two-ray polar wedge setup. -/
def pstarWedgeTMin (N : ℕ) (ε C₁ : ℝ) : ℝ := 8 * pstarWedgeRin N ε C₁

/-- Outer headroom factor `R_loc / (C₂ * t)` for UTS + interleaved `r^{1/4}` decay. -/
def pstarWedgeRlocFac (N : ℕ) (ε : ℝ) : ℝ :=
  512 * Real.exp (utsGrowthSheets + 2) * pstarWedgeLam N ε

theorem pstarWedgeLam_ge_32 (N : ℕ) (ε : ℝ) : 32 ≤ pstarWedgeLam N ε := le_max_right _ _

theorem pstarWedgeLam_ge_ratio (N : ℕ) (ε : ℝ) :
    pstarFourthRootRatio (pstarInterleavedCurvConst N ε) ≤ pstarWedgeLam N ε := le_max_left _ _

theorem pstarWedgeR0Fac_gt_one : 1 < pstarWedgeR0Fac := by
  unfold pstarWedgeR0Fac
  exact Real.one_lt_exp_iff.mpr (by linarith only [utsGrowthSheets_gt_ten])

theorem pstarWedgeRin_ge_core (N : ℕ) (ε C₁ : ℝ) :
    2 * pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 200 ≤ pstarWedgeRin N ε C₁ := by
  unfold pstarWedgeRin
  have h1 : 0 ≤ 16 * Real.pi * (N : ℝ) := by positivity
  have h2 : 0 ≤ 16 * pstarWedgeLam N ε * pstarWedgeR0Fac := by
    have := pstarWedgeLam_ge_32 N ε; have := pstarWedgeR0Fac_gt_one; positivity
  linarith only [h1, h2]

theorem pstarWedgeR1_ge_8 (N : ℕ) (ε C₁ : ℝ) : 8 ≤ pstarWedgeR1 N ε C₁ := by
  unfold pstarWedgeR1
  have h1 := pstarWedgeRin_ge_core N ε C₁
  have h2 := pstarSurfaceCoreRadius_ge_8 C₁
  have h3 := cm4HalfStableFactor_gt_288048
  linarith only [h1, h2, h3]

/-! ## 2. Height & Anchor-Distance Bounds on `g.Ψ` and `oh.Ψ₂` -/

/-- Self-contained height bound `|g.u w| ≤ 3 * s + ε * e^{w.re}` on `g.Ψ`'s domain (and hence also
on `oh.Ψ₂`'s domain via `oh.interleaved`). -/
theorem pstar_wedge_graphs_height_le
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    (hs : 0 < s) (hε0 : 0 < ε) (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hscale : 4 * s < R_loc / (2 * C₂)) :
    (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      |g.u w| ≤ 3 * s + ε * Real.exp w.re) ∧
    (∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2),
      |oh.u₂ w| ≤ 3 * s + ε * Real.exp w.re) := by
  have h1 : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      |g.u w| ≤ 3 * s + ε * Real.exp w.re := by
    intro w hw
    obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hnear⟩ := g.near_center
    set w₀ : ℂ := (Real.log s : ℂ) + (θ₀ : ℂ) * I
    have hw₀_in : w₀ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp [w₀]; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
       by simp [w₀]; exact Real.log_lt_log hs (by linarith only [hscale, hs]),
       by simp [w₀]; exact hθ₀_lo, by simp [w₀]; exact hθ₀_hi⟩
    have hu₀_le : |g.u w₀| ≤ 2 * s := by
      have hnorm : ‖coordinateToEuclidean (g.T (Y (g.Ψ w₀) - Y y))‖ ≤ 2 * s := by
        rw [pstar_orth_norm_eq g.T g.mg.orthogonal, map_sub, ← dist_eq_norm, dist_comm]
        exact dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hnear
      rw [g.mg.graph w₀ hw₀_in] at hnorm
      have hsq : |g.u w₀| ^ 2 ≤ (2 * s) ^ 2 := by
        have h1' : |g.u w₀| ^ 2 ≤ ‖coordinateToEuclidean (logarithmicGraph g.u w₀)‖ ^ 2 := by
          rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          nlinarith only [sq_nonneg |(Complex.exp w₀).re|, sq_nonneg |(Complex.exp w₀).im|]
        exact h1'.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
    have hdu_bd : ∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, ∀ v : ℂ,
        |fderiv ℝ g.u z v| ≤ ε * Real.exp z.re * ‖v‖ := fun z hz v => by
      have hgn : ‖utsMgGrad g.u z‖ ≤ ε * Real.exp z.re := by
        have hg := g.mg.gradient z hz
        have hsq : ‖utsMgGrad g.u z‖ ^ 2 ≤ (ε * Real.exp z.re) ^ 2 := by
          rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
          simpa [show (2 : ℕ) * z.re = 2 * z.re by ring] using hg
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hinner : fderiv ℝ g.u z v = ⟪utsMgGrad g.u z, v⟫ := by
        rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        have hex := real_linear_complex_expansion (fderiv ℝ g.u z) v
        simp only [smul_eq_mul] at hex; rw [hex]; simp [utsMgGrad]
      rw [hinner]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgn (norm_nonneg _))
    set w₁ : ℂ := (Real.log s : ℂ) + (w.im : ℂ) * I
    have hseg_ang : ∀ τ ∈ Icc (0 : ℝ) 1,
        w₀ + (τ : ℂ) * (w₁ - w₀) ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun τ hτ => by
      have hre : (w₀ + (τ : ℂ) * (w₁ - w₀)).re = Real.log s := by simp [w₀, w₁]
      have him : (w₀ + (τ : ℂ) * (w₁ - w₀)).im = (1 - τ) * θ₀ + τ * w.im := by simp [w₀, w₁]; ring
      refine ⟨by rw [hre]; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
        by rw [hre]; exact Real.log_lt_log hs (by linarith only [hscale, hs]), ?_, ?_⟩
      · rw [him]
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
        · linarith only [hθ₀_lo]
        · have h1' : (1 - τ) * g.α ≤ (1 - τ) * θ₀ :=
            mul_le_mul_of_nonneg_left hθ₀_lo.le (by linarith only [hτ.2])
          have h2' : τ * g.α < τ * w.im := mul_lt_mul_of_pos_left hw.2.2.1 hτ0
          linarith only [h1', h2']
      · rw [him]
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
        · linarith only [hθ₀_hi]
        · have h1' : (1 - τ) * θ₀ ≤ (1 - τ) * (g.α + 2 * Real.pi * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hθ₀_hi.le (by linarith only [hτ.2])
          have h2' : τ * w.im < τ * (g.α + 2 * Real.pi * (N : ℝ)) := mul_lt_mul_of_pos_left hw.2.2.2 hτ0
          linarith only [h1', h2']
    have hang_diff : |g.u w₁ - g.u w₀| ≤ (1 / 100 : ℝ) * s := by
      let f : ℝ → ℝ := fun τ => g.u (w₀ + (τ : ℂ) * (w₁ - w₀))
      have hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt f (fderiv ℝ g.u (w₀ + (τ : ℂ) * (w₁ - w₀)) (w₁ - w₀)) τ :=
        fun τ hτ => by
          have hlin : HasDerivAt (fun x : ℝ => w₀ + (x : ℂ) * (w₁ - w₀)) (w₁ - w₀) τ := by
            simpa using ((hasDerivAt_id τ).ofReal_comp.mul_const (w₁ - w₀)).const_add w₀
          exact ((g.mg.smooth _ (hseg_ang τ hτ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hlin
      have hbd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖deriv f τ‖ ≤ (1 / 100 : ℝ) * s := fun τ hτ => by
        rw [(hd τ hτ).deriv, Real.norm_eq_abs]
        have hre : (w₀ + (τ : ℂ) * (w₁ - w₀)).re = Real.log s := by simp [w₀, w₁]
        have h1' := hdu_bd _ (hseg_ang τ hτ) (w₁ - w₀)
        rw [hre, Real.exp_log hs] at h1'
        have hnorm : ‖w₁ - w₀‖ ≤ 2 * Real.pi * (N : ℝ) := by
          have hdiff : w₁ - w₀ = ((w.im - θ₀ : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [w₀, w₁]
          rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith only [hθ₀_hi, hw.2.2.1], by linarith only [hθ₀_lo, hw.2.2.2]⟩
        calc |fderiv ℝ g.u (w₀ + (τ : ℂ) * (w₁ - w₀)) (w₁ - w₀)|
            ≤ ε * s * ‖w₁ - w₀‖ := h1'
          _ ≤ ε * s * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = (2 * Real.pi * (N : ℝ) * ε) * s := by ring
          _ ≤ (1 / 100 : ℝ) * s := mul_le_mul_of_nonneg_right hNε hs.le
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun τ hτ => (hd τ hτ).differentiableAt) hbd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      simpa [f] using hmvt
    have hrad_diff : |g.u w - g.u w₁| ≤ ε * (Real.exp w.re + s) := by
      let a : ℝ := min (Real.log s) w.re
      let b : ℝ := max (Real.log s) w.re
      have hab : a ≤ b := min_le_max
      have hseg_rad : ∀ x ∈ Icc a b, (x : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        fun x hx => by
          have hlo : Real.log (s / 4) < a := lt_min (Real.log_lt_log (by positivity) (by linarith only [hs])) hw.1
          have hhi : b < Real.log (R_loc / (2 * C₂)) := max_lt (Real.log_lt_log hs (by linarith only [hscale, hs])) hw.2.1
          exact ⟨by simp; linarith only [hlo, hx.1], by simp; linarith only [hhi, hx.2],
            by simp; exact hw.2.2.1, by simp; exact hw.2.2.2⟩
      let fr : ℝ → ℝ := fun x => g.u ((x : ℂ) + (w.im : ℂ) * I)
      have hdr : ∀ x ∈ uIcc a b, HasDerivAt fr (fderiv ℝ g.u ((x : ℂ) + (w.im : ℂ) * I) 1) x := fun x hx => by
        rw [uIcc_of_le hab] at hx
        have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (w.im : ℂ) * I) 1 x := by
          simpa using (hasDerivAt_id x).ofReal_comp.add_const ((w.im : ℂ) * I)
        exact ((g.mg.smooth _ (hseg_rad x hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hlin
      have hcont : ContinuousOn (fun x : ℝ => fderiv ℝ g.u ((x : ℂ) + (w.im : ℂ) * I) 1) (Icc a b) := fun x hx => by
        have hfd := ((g.mg.smooth _ (hseg_rad x hx)).fderiv_right (m := (1 : ℕ∞)) (by simp)).continuousAt
        have hc : ContinuousAt (fun t : ℝ => (t : ℂ) + (w.im : ℂ) * I) x :=
          (Complex.continuous_ofReal.add continuous_const).continuousAt
        exact ((ContinuousAt.comp (g := fderiv ℝ g.u) (f := fun t : ℝ => (t : ℂ) + (w.im : ℂ) * I)
          hfd hc).clm_apply continuousAt_const).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdr (hcont.intervalIntegrable_of_Icc hab)
      have hbound_ab : |fr b - fr a| ≤ ε * (Real.exp b - Real.exp a) := by
        rw [← hftc, ← Real.norm_eq_abs]
        calc ‖∫ x in a..b, fderiv ℝ g.u ((x : ℂ) + (w.im : ℂ) * I) 1‖
            ≤ ∫ x in a..b, ‖fderiv ℝ g.u ((x : ℂ) + (w.im : ℂ) * I) 1‖ :=
              intervalIntegral.norm_integral_le_integral_norm hab
          _ ≤ ∫ x in a..b, ε * Real.exp x :=
              intervalIntegral.integral_mono_on hab (hcont.norm.intervalIntegrable_of_Icc hab)
                ((continuous_const.mul Real.continuous_exp).intervalIntegrable _ _) fun x hx => by
                  rw [Real.norm_eq_abs]; simpa using hdu_bd _ (hseg_rad x hx) 1
          _ = ε * (Real.exp b - Real.exp a) := by rw [intervalIntegral.integral_const_mul, integral_exp]
      have hdiff_eq : |g.u w - g.u w₁| = |fr b - fr a| := by
        have hw_eq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
        rcases le_total (Real.log s) w.re with hle | hge
        · rw [show a = Real.log s from min_eq_left hle, show b = w.re from max_eq_right hle]
          dsimp only [fr, w₁]; rw [hw_eq]
        · rw [show a = w.re from min_eq_right hge, show b = Real.log s from max_eq_left hge, abs_sub_comm]
          dsimp only [fr, w₁]; rw [hw_eq]
      have hexp_le : Real.exp b - Real.exp a ≤ Real.exp w.re + s := by
        rcases le_total (Real.log s) w.re with hle | hge
        · rw [show b = w.re from max_eq_right hle, show a = Real.log s from min_eq_left hle, Real.exp_log hs]
          linarith only [hs]
        · rw [show b = Real.log s from max_eq_left hge, show a = w.re from min_eq_right hge, Real.exp_log hs]
          linarith only [Real.exp_pos w.re]
      rw [hdiff_eq]; exact hbound_ab.trans (mul_le_mul_of_nonneg_left hexp_le hε0.le)
    have htri1 : |g.u w| ≤ |g.u w - g.u w₁| + |g.u w₁ - g.u w₀| + |g.u w₀| := by
      have ha := abs_sub_le (g.u w) (g.u w₁) 0; have hb := abs_sub_le (g.u w₁) (g.u w₀) 0
      simp only [sub_zero] at ha hb; linarith only [ha, hb]
    have hε_le : ε ≤ 1 / 100 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
        by_contra hlt; push Not at hlt
        have hN0_nat : N = 0 := by
          have : N < 1 := by exact_mod_cast hlt
          omega
        have hN0_r : (N : ℝ) = 0 := by exact_mod_cast hN0_nat
        have h1' := hw.2.2.1; have h2' := hw.2.2.2
        rw [hN0_r] at h2'; linarith only [h1', h2']
      have h6 : 6 ≤ 2 * Real.pi * (N : ℝ) := by nlinarith only [hN1, Real.pi_gt_three]
      nlinarith only [hNε, h6, hε0]
    nlinarith only [htri1, hrad_diff, hang_diff, hu₀_le, hε_le, hs]
  refine ⟨h1, fun w₂ hw₂ => ?_⟩
  obtain ⟨w_lo, hw_lo, w_hi, hw_hi, hexp_lo, hexp_hi, hlt_lo, hlt_hi⟩ := oh.interleaved w₂ hw₂
  have hre_lo : w_lo.re = w₂.re := Real.exp_injective (by
    have := congrArg (fun z : ℂ => ‖z‖) hexp_lo; simpa [Complex.norm_exp] using this)
  have hre_hi : w_hi.re = w₂.re := Real.exp_injective (by
    have := congrArg (fun z : ℂ => ‖z‖) hexp_hi; simpa [Complex.norm_exp] using this)
  have hb_lo := abs_le.mp (hre_lo ▸ h1 w_lo hw_lo)
  have hb_hi := abs_le.mp (hre_hi ▸ h1 w_hi hw_hi)
  exact abs_le.mpr ⟨by linarith only [hb_lo.1, hlt_lo], by linarith only [hb_hi.2, hlt_hi]⟩

/-- Intrinsic distance from `y₀` to any point `Ψ w` (`e^{w.re} ≥ s`) on an `AlmostFlatMultigraph`
anchored by `Ψ(log s + θ₀ I) ∈ ℬ_{R_ca s}(y₀)`:
`d(y₀, Ψ w) < ENNReal.ofReal ((R_ca + 4π N_t) * s + (1 + ε_g) * e^{w.re})`. -/
theorem pstar_wedge_graph_dist_bound
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (y₀ : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α ε_g s R_ca θ₀ : ℝ} {N_t : ℕ}
    (mg : AlmostFlatMultigraph (fun q => Y q - Y y₀) (surfaceCurvatureScale Y) T Ψ u ρ₁ ρ₂ α N_t ε_g)
    (hs : 0 < s) (hRca : 0 ≤ R_ca) (hε0 : 0 ≤ ε_g) (hε1 : ε_g ≤ 1 / 1000)
    (hρ₁ : 0 < ρ₁) (hρ₁_lt : ρ₁ < s) (hs_lt : s < ρ₂)
    (hθ₀_lo : α < θ₀) (hθ₀_hi : θ₀ < α + 2 * Real.pi * (N_t : ℝ))
    (hanchor0 : riemannianEDistOf g y₀ (Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) <
      ENNReal.ofReal (R_ca * s))
    {w : ℂ} (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N_t) (hw_ge : Real.log s ≤ w.re) :
    riemannianEDistOf g y₀ (Ψ w) <
      ENNReal.ofReal (R_ca * s + 4 * Real.pi * (N_t : ℝ) * s + (1 + ε_g) * Real.exp w.re) := by
  let U := almostFlatLogRegion ρ₁ ρ₂ α N_t
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hslope : ∀ z ∈ U, ‖utsMgSlope u z‖ ≤ ε_g := fun z hz => by
    rw [uts_mg_slope_norm]
    have hgn : ‖utsMgGrad u z‖ ≤ ε_g * Real.exp z.re := by
      have hg := mg.gradient z hz
      have hsq : ‖utsMgGrad u z‖ ^ 2 ≤ (ε_g * Real.exp z.re) ^ 2 := by
        rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
        simpa [show (2 : ℕ) * z.re = 2 * z.re by ring] using hg
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc Real.exp (-z.re) * ‖utsMgGrad u z‖
        ≤ Real.exp (-z.re) * (ε_g * Real.exp z.re) := mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
      _ = ε_g * (Real.exp (-z.re) * Real.exp z.re) := by ring
      _ = ε_g := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  set w₀ : ℂ := (Real.log s : ℂ) + (θ₀ : ℂ) * I
  set w₁ : ℂ := (Real.log s : ℂ) + (w.im : ℂ) * I
  have hseg1 : ∀ τ ∈ Icc (0 : ℝ) 1, w₀ + (τ : ℂ) * (w₁ - w₀) ∈ U := fun τ hτ => by
    have hre : (w₀ + (τ : ℂ) * (w₁ - w₀)).re = Real.log s := by simp [w₀, w₁]
    have him : (w₀ + (τ : ℂ) * (w₁ - w₀)).im = (1 - τ) * θ₀ + τ * w.im := by simp [w₀, w₁]; ring
    refine ⟨by rw [hre]; exact Real.log_lt_log hρ₁ hρ₁_lt, by rw [hre]; exact Real.log_lt_log hs hs_lt, ?_, ?_⟩
    · rw [him]
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
      · linarith only [hθ₀_lo]
      · have h1 : (1 - τ) * α ≤ (1 - τ) * θ₀ := mul_le_mul_of_nonneg_left hθ₀_lo.le (by linarith only [hτ.2])
        have h2 : τ * α < τ * w.im := mul_lt_mul_of_pos_left hw.2.2.1 hτ0
        linarith only [h1, h2]
    · rw [him]
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
      · linarith only [hθ₀_hi]
      · have h1 : (1 - τ) * θ₀ ≤ (1 - τ) * (α + 2 * Real.pi * (N_t : ℝ)) :=
          mul_le_mul_of_nonneg_left hθ₀_hi.le (by linarith only [hτ.2])
        have h2 : τ * w.im < τ * (α + 2 * Real.pi * (N_t : ℝ)) := mul_lt_mul_of_pos_left hw.2.2.2 hτ0
        linarith only [h1, h2]
  have hd1 := (pstar_surface_log_graph_segment_dist g embedded smoothY isometric regular y₀
    mg.orthogonal hU_open mg.smooth mg.graph hε0 (a := w₀) (b := w₁)
    hseg1 (fun τ hτ => hslope _ (hseg1 τ hτ))).2
  have hmax1 : max (Real.exp w₀.re) (Real.exp w₁.re) = s := by
    simp [w₀, w₁, Real.exp_log hs]
  rw [hmax1] at hd1
  have hnorm1 : ‖w₁ - w₀‖ ≤ 2 * Real.pi * (N_t : ℝ) := by
    have hdiff : w₁ - w₀ = ((w.im - θ₀ : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [w₀, w₁]
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hθ₀_hi, hw.2.2.1], by linarith only [hθ₀_lo, hw.2.2.2]⟩
  have hd1' : riemannianEDistOf g (Ψ w₀) (Ψ w₁) ≤ ENNReal.ofReal (4 * Real.pi * (N_t : ℝ) * s) :=
    hd1.trans (ENNReal.ofReal_le_ofReal (by
      have h1 : (1 + ε_g) * s * ‖w₁ - w₀‖ ≤ 2 * s * (2 * Real.pi * (N_t : ℝ)) :=
        mul_le_mul (by nlinarith only [hε1, hs]) hnorm1 (norm_nonneg _) (by positivity)
      linarith only [h1]))
  have hseg2 : ∀ x ∈ Icc (Real.log s) w.re, (x : ℂ) + (w.im : ℂ) * I ∈ U := fun x hx =>
    ⟨by simp; exact (Real.log_lt_log hρ₁ hρ₁_lt).trans_le hx.1,
     by simp; exact hx.2.trans_lt hw.2.1, by simp; exact hw.2.2.1, by simp; exact hw.2.2.2⟩
  have hd2 := (pstar_surface_log_graph_radial_dist g embedded smoothY isometric regular y₀
    mg.orthogonal hU_open mg.smooth mg.graph hw_ge hε0 hseg2 (fun x hx => hslope _ (hseg2 x hx))).2
  have hw_eq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
  rw [hw_eq] at hd2
  have hd2' : riemannianEDistOf g (Ψ w₁) (Ψ w) ≤ ENNReal.ofReal ((1 + ε_g) * Real.exp w.re) :=
    hd2.trans (ENNReal.ofReal_le_ofReal (by
      rw [Real.exp_log hs]; nlinarith only [hε0, hs]))
  calc riemannianEDistOf g y₀ (Ψ w)
      ≤ riemannianEDistOf g y₀ (Ψ w₀) + riemannianEDistOf g (Ψ w₀) (Ψ w) :=
        riemannianEDistOf_triangle g y₀ (Ψ w₀) (Ψ w)
    _ ≤ riemannianEDistOf g y₀ (Ψ w₀) + (riemannianEDistOf g (Ψ w₀) (Ψ w₁) + riemannianEDistOf g (Ψ w₁) (Ψ w)) :=
        add_le_add le_rfl (riemannianEDistOf_triangle g (Ψ w₀) (Ψ w₁) (Ψ w))
    _ < ENNReal.ofReal (R_ca * s) + (ENNReal.ofReal (4 * Real.pi * (N_t : ℝ) * s) +
          ENNReal.ofReal ((1 + ε_g) * Real.exp w.re)) := by
        have hlt1 : riemannianEDistOf g y₀ (Ψ w₀) +
            (ENNReal.ofReal (4 * Real.pi * (N_t : ℝ) * s) + ENNReal.ofReal ((1 + ε_g) * Real.exp w.re)) <
            ENNReal.ofReal (R_ca * s) +
            (ENNReal.ofReal (4 * Real.pi * (N_t : ℝ) * s) + ENNReal.ofReal ((1 + ε_g) * Real.exp w.re)) :=
          ENNReal.add_lt_add_right (by simp) hanchor0
        exact (add_le_add le_rfl (add_le_add hd1' hd2')).trans_lt hlt1
    _ = ENNReal.ofReal (R_ca * s + 4 * Real.pi * (N_t : ℝ) * s + (1 + ε_g) * Real.exp w.re) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg hRca hs.le) (by positivity), add_assoc]

/-! ## 3. Polar-Wedge Angle Splitting from Two Distinct Unit Directions -/

/-- Any two distinct unit directions `u₁, u₂ ∈ ℂ` determine two disjoint open polar wedges
`W_a = pstarPolarWedgePlane θ_a θ_b R` and `W_b = pstarPolarWedgePlane θ_b (θ_a + 2π) R`
whose union is `(ball 0 R \ {0}) \ (ray u₁ ∪ ray u₂)`. -/
theorem pstar_two_directions_wedge_split {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hne : u₁ ≠ u₂) {R : ℝ} :
    ∃ θ_a θ_b : ℝ, θ_a < θ_b ∧ θ_b < θ_a + 2 * Real.pi ∧
      (∀ τ : ℝ, 0 < τ → τ • u₁ ∉ pstarPolarWedgePlane θ_a θ_b R ∧
        τ • u₁ ∉ pstarPolarWedgePlane θ_b (θ_a + 2 * Real.pi) R ∧
        τ • u₂ ∉ pstarPolarWedgePlane θ_a θ_b R ∧
        τ • u₂ ∉ pstarPolarWedgePlane θ_b (θ_a + 2 * Real.pi) R) ∧
      Disjoint (pstarPolarWedgePlane θ_a θ_b R) (pstarPolarWedgePlane θ_b (θ_a + 2 * Real.pi) R) ∧
      (∀ z ∈ ball (0 : ℂ) R, z ≠ 0 →
        (∀ τ : ℝ, 0 < τ → z ≠ τ • u₁) → (∀ τ : ℝ, 0 < τ → z ≠ τ • u₂) →
        z ∈ pstarPolarWedgePlane θ_a θ_b R ∨ z ∈ pstarPolarWedgePlane θ_b (θ_a + 2 * Real.pi) R) := by
  have hpi := Real.pi_pos
  set α₁ : ℝ := Complex.arg u₁
  set α₂ : ℝ := Complex.arg u₂
  have hu₁_pol : Complex.exp ((α₁ : ℂ) * I) = u₁ := by
    have := Complex.norm_mul_exp_arg_mul_I u₁; rw [hu₁, Complex.ofReal_one, one_mul] at this; exact this
  have hu₂_pol : Complex.exp ((α₂ : ℂ) * I) = u₂ := by
    have := Complex.norm_mul_exp_arg_mul_I u₂; rw [hu₂, Complex.ofReal_one, one_mul] at this; exact this
  have hα_ne : α₁ ≠ α₂ := fun h => hne (by rw [← hu₁_pol, ← hu₂_pol, h])
  set θ_a : ℝ := min α₁ α₂
  set θ_b : ℝ := max α₁ α₂
  have hθ_lt : θ_a < θ_b := lt_of_le_of_ne min_le_max (by
    dsimp only [θ_a, θ_b]
    rcases le_total α₁ α₂ with h | h
    · rwa [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact hα_ne.symm)
  have hθa_range : -Real.pi < θ_a ∧ θ_a ≤ Real.pi :=
    ⟨lt_min (Complex.neg_pi_lt_arg u₁) (Complex.neg_pi_lt_arg u₂),
     le_trans (min_le_left _ _) (Complex.arg_le_pi u₁)⟩
  have hθb_range : -Real.pi < θ_b ∧ θ_b ≤ Real.pi :=
    ⟨lt_of_lt_of_le (Complex.neg_pi_lt_arg u₁) (le_max_left _ _),
     max_le (Complex.arg_le_pi u₁) (Complex.arg_le_pi u₂)⟩
  have hθ_2pi : θ_b < θ_a + 2 * Real.pi := by linarith only [hθa_range.1, hθb_range.2]
  have hθ_2pi' : θ_a + 2 * Real.pi < θ_b + 2 * Real.pi := by linarith only [hθ_lt]
  have hray_arg : ∀ (u : ℂ) (τ : ℝ), ‖u‖ = 1 → 0 < τ →
      τ • u = polarCartesian (polarParameterCLM (τ, Complex.arg u)) := fun u τ hu hτ => by
    have hpol : polarCartesian (polarParameterCLM (τ, Complex.arg u)) =
        (τ : ℂ) * Complex.exp ((Complex.arg u : ℂ) * I) := by
      simp [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul]
    rw [hpol, Complex.real_smul]
    have h1 := Complex.norm_mul_exp_arg_mul_I u; rw [hu, Complex.ofReal_one, one_mul] at h1
    rw [h1]
  have hnot_in_wedge : ∀ {t₁ t₂ : ℝ} (ht1 : t₁ < t₂) (ht2 : t₂ < t₁ + 2 * Real.pi)
      {r_z θ_z : ℝ}, 0 < r_z → (θ_z = t₁ ∨ θ_z = t₂ ∨ θ_z = t₁ - 2 * Real.pi ∨ θ_z = t₂ - 2 * Real.pi) →
      polarCartesian (polarParameterCLM (r_z, θ_z)) ∉ pstarPolarWedgePlane t₁ t₂ R := by
    intro t₁ t₂ ht1 ht2 r_z θ_z hr_z hθ_eq hmem
    obtain ⟨r', hr', θ', hθ', heq⟩ := hmem
    have hr_eq : r' = r_z := by
      have h1 := congrArg (fun z : ℂ => ‖z‖) heq
      rw [polarCartesian_parameter_norm hr'.1.le, polarCartesian_parameter_norm hr_z.le] at h1
      exact h1.symm
    have hexp_eq : Complex.exp ((θ' : ℂ) * I) = Complex.exp ((θ_z : ℂ) * I) := by
      have hpol : ∀ ρ φ : ℝ, polarCartesian (polarParameterCLM (ρ, φ)) =
          (ρ : ℂ) * Complex.exp ((φ : ℂ) * I) := fun ρ φ => by
        simp [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul]
      rw [hpol, hpol, hr_eq] at heq
      exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_z.ne') heq).symm
    have hdiff_exp : Complex.exp (((θ' - θ_z : ℝ) : ℂ) * I) = 1 := by
      rw [show ((θ' - θ_z : ℝ) : ℂ) * I = (θ' : ℂ) * I - (θ_z : ℂ) * I by push_cast; ring,
        Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
    have him : θ' - θ_z = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk; simpa using this
    rcases hθ_eq with rfl | rfl | rfl | rfl
    · have hk0 : (0 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 :=
        ⟨by nlinarith only [him, hθ'.1, hpi], by nlinarith only [him, hθ'.2, ht2, hpi]⟩
      have h1 : (0 : ℤ) < k := by exact_mod_cast hk0.1
      have h2 : k < (1 : ℤ) := by exact_mod_cast hk0.2
      omega
    · have hk0 : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 0 :=
        ⟨by nlinarith only [him, hθ'.1, ht2, hpi], by nlinarith only [him, hθ'.2, hpi]⟩
      have h1 : (-1 : ℤ) < k := by exact_mod_cast hk0.1
      have h2 : k < (0 : ℤ) := by exact_mod_cast hk0.2
      omega
    · have hk0 : (1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 2 :=
        ⟨by nlinarith only [him, hθ'.1, hpi], by nlinarith only [him, hθ'.2, ht2, hpi]⟩
      have h1 : (1 : ℤ) < k := by exact_mod_cast hk0.1
      have h2 : k < (2 : ℤ) := by exact_mod_cast hk0.2
      omega
    · have hk0 : (0 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 :=
        ⟨by nlinarith only [him, hθ'.1, ht2, hpi], by nlinarith only [him, hθ'.2, hpi]⟩
      have h1 : (0 : ℤ) < k := by exact_mod_cast hk0.1
      have h2 : k < (1 : ℤ) := by exact_mod_cast hk0.2
      omega
  refine ⟨θ_a, θ_b, hθ_lt, hθ_2pi, ?_, ?_, ?_⟩
  · intro τ hτ
    have hα₁_mem : α₁ = θ_a ∨ α₁ = θ_b := by
      rcases le_total α₁ α₂ with h | h
      · exact Or.inl (min_eq_left h).symm
      · exact Or.inr (max_eq_left h).symm
    have hα₂_mem : α₂ = θ_a ∨ α₂ = θ_b := by
      rcases le_total α₁ α₂ with h | h
      · exact Or.inr (max_eq_right h).symm
      · exact Or.inl (min_eq_right h).symm
    rw [hray_arg u₁ τ hu₁ hτ, hray_arg u₂ τ hu₂ hτ]
    refine ⟨hnot_in_wedge hθ_lt hθ_2pi hτ (by
        change α₁ = θ_a ∨ α₁ = θ_b ∨ _
        rcases hα₁_mem with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)),
      hnot_in_wedge hθ_2pi hθ_2pi' hτ (by
        change α₁ = θ_b ∨ α₁ = θ_a + 2 * Real.pi ∨ α₁ = θ_b - 2 * Real.pi ∨ α₁ = θ_a + 2 * Real.pi - 2 * Real.pi
        rcases hα₁_mem with h | h
        · exact Or.inr (Or.inr (Or.inr (by linarith only [h])))
        · exact Or.inl h),
      hnot_in_wedge hθ_lt hθ_2pi hτ (by
        change α₂ = θ_a ∨ α₂ = θ_b ∨ _
        rcases hα₂_mem with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)),
      hnot_in_wedge hθ_2pi hθ_2pi' hτ (by
        change α₂ = θ_b ∨ α₂ = θ_a + 2 * Real.pi ∨ α₂ = θ_b - 2 * Real.pi ∨ α₂ = θ_a + 2 * Real.pi - 2 * Real.pi
        rcases hα₂_mem with h | h
        · exact Or.inr (Or.inr (Or.inr (by linarith only [h])))
        · exact Or.inl h)⟩
  · rw [Set.disjoint_left]
    rintro z ⟨r₁, hr₁, φ₁, hφ₁, rfl⟩ ⟨r₂, hr₂, φ₂, hφ₂, heq⟩
    have hr_eq : r₂ = r₁ := by
      have h1 := congrArg (fun x : ℂ => ‖x‖) heq
      rw [polarCartesian_parameter_norm hr₂.1.le, polarCartesian_parameter_norm hr₁.1.le] at h1
      exact h1.symm
    have hexp_eq : Complex.exp ((φ₂ : ℂ) * I) = Complex.exp ((φ₁ : ℂ) * I) := by
      have hpol : ∀ ρ φ : ℝ, polarCartesian (polarParameterCLM (ρ, φ)) =
          (ρ : ℂ) * Complex.exp ((φ : ℂ) * I) := fun ρ φ => by
        simp [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul]
      rw [hpol, hpol, hr_eq] at heq
      exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₁.1.ne') heq).symm
    have hdiff_exp : Complex.exp (((φ₂ - φ₁ : ℝ) : ℂ) * I) = 1 := by
      rw [show ((φ₂ - φ₁ : ℝ) : ℂ) * I = (φ₂ : ℂ) * I - (φ₁ : ℂ) * I by push_cast; ring,
        Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
    have him : φ₂ - φ₁ = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk; simpa using this
    have hk0 : (0 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 :=
      ⟨by nlinarith only [him, hφ₁.2, hφ₂.1, hpi], by nlinarith only [him, hφ₁.1, hφ₂.2, hpi]⟩
    have h1 : (0 : ℤ) < k := by exact_mod_cast hk0.1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk0.2
    omega
  · intro z hz hz0 hne1 hne2
    set r_z : ℝ := ‖z‖
    set φ_z : ℝ := Complex.arg z
    have hr_pos : 0 < r_z := norm_pos_iff.mpr hz0
    have hr_lt : r_z < R := mem_ball_zero_iff.mp hz
    have hφ_ne_a : φ_z ≠ θ_a := by
      intro heq
      have h1 : z = r_z • Complex.exp ((θ_a : ℂ) * I) := by
        rw [Complex.real_smul, ← heq]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
      rcases le_total α₁ α₂ with h | h
      · rw [show θ_a = α₁ from min_eq_left h, hu₁_pol] at h1; exact hne1 r_z hr_pos h1
      · rw [show θ_a = α₂ from min_eq_right h, hu₂_pol] at h1; exact hne2 r_z hr_pos h1
    have hφ_ne_b : φ_z ≠ θ_b := by
      intro heq
      have h1 : z = r_z • Complex.exp ((θ_b : ℂ) * I) := by
        rw [Complex.real_smul, ← heq]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
      rcases le_total α₁ α₂ with h | h
      · rw [show θ_b = α₂ from max_eq_right h, hu₂_pol] at h1; exact hne2 r_z hr_pos h1
      · rw [show θ_b = α₁ from max_eq_left h, hu₁_pol] at h1; exact hne1 r_z hr_pos h1
    have hpol_z : ∀ k : ℤ, polarCartesian (polarParameterCLM (r_z, φ_z + (k : ℝ) * (2 * Real.pi))) = z := fun k => by
      have h1 : polarCartesian (polarParameterCLM (r_z, φ_z + (k : ℝ) * (2 * Real.pi))) =
          (r_z : ℂ) * Complex.exp (((φ_z + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) := by
        simp [polarCartesian, polarParameterCLM_apply, polarUnitDirection, Complex.real_smul]
      rw [h1, show ((φ_z + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I =
          (φ_z : ℂ) * I + (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩, mul_one]
      exact Complex.norm_mul_exp_arg_mul_I z
    rcases lt_or_gt_of_ne hφ_ne_a with hlt_a | hgt_a
    · refine Or.inr ⟨r_z, ⟨hr_pos, hr_lt⟩, φ_z + 2 * Real.pi, ⟨?_, ?_⟩, by simpa using (hpol_z 1).symm⟩
      · linarith only [Complex.neg_pi_lt_arg z, hθb_range.2]
      · linarith only [hlt_a]
    · rcases lt_or_gt_of_ne hφ_ne_b with hlt_b | hgt_b
      · exact Or.inl ⟨r_z, ⟨hr_pos, hr_lt⟩, φ_z, ⟨hgt_a, hlt_b⟩, by simpa using (hpol_z 0).symm⟩
      · refine Or.inr ⟨r_z, ⟨hr_pos, hr_lt⟩, φ_z, ⟨hgt_b, ?_⟩, by simpa using (hpol_z 0).symm⟩
        linarith only [Complex.arg_le_pi z, hθa_range.1]

end PStarSurfaceWedgePrep
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstarWedgeR1_ge_8
#print axioms TwoAxisHelicoid.pstar_wedge_graphs_height_le
#print axioms TwoAxisHelicoid.pstar_wedge_graph_dist_bound
#print axioms TwoAxisHelicoid.pstar_two_directions_wedge_split
