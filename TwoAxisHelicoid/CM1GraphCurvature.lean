import TwoAxisHelicoid.UTSMinimalGraphGauss
import TwoAxisHelicoid.PlanarMinimalGraphSeparationEstimate
import TwoAxisHelicoid.AlmostFlatSubsectorStrip
import TwoAxisHelicoid.LogarithmicGraphRegularity

/-!
# CM I Spacer-Route Graph Curvature Transfer (No Schauder Needed)

Proves sharp quantitative curvature estimates for smooth minimal graphs with small slope or
trapped close to a curvature-controlled barrier wall, using `uts_mg_oscillation_curvature`
(`TwoAxisHelicoid.UTSMinimalGraphGauss`) + `minimal_graph_second_derivative_le_curvature` +
`planar_directional_derivative_interpolation` (zero Schauder estimates and zero stability mass
integrals):

* `cm1_small_slope_curvature_bound`: a smooth minimal graph over `ball a R` with `‖utsMgGrad u‖ ≤ ε`
  (`0 ≤ ε ≤ 1 / 3`) satisfies `chartCurvatureScale (euclideanGraph u) a ≤ 512 * ε / R`.
* `cm1_graph_grad_oscillation_of_curvature`: a smooth minimal graph over `ball a R` with
  `‖utsMgGrad u‖ ≤ 1 / 2` and `chartCurvatureScale (euclideanGraph u) ≤ K` satisfies
  `‖utsMgGrad u z - utsMgGrad u a‖ ≤ 14 * K * ‖z - a‖` for all `z ∈ ball a R`.
* `cm1_diff_grad_bound_of_gap`: two smooth minimal graphs `u₁, v` over `ball a R` with slopes
  `≤ 1 / 2` and `|v - u₁| ≤ w₀` (`0 ≤ w₀ ≤ 5376 * R`) satisfy
  `‖utsMgGrad v z - utsMgGrad u₁ z‖ ≤ 1700 * √(w₀ / R)` for all `z ∈ ball a (R / 2)`.
* `cm1_trapped_sheet_curvature_of_wall`: if `u₁, v` are smooth minimal graphs over `ball a R`
  with slopes `≤ 1 / 3`, `chartCurvatureScale (euclideanGraph u₁) ≤ K₁`, and `|v - u₁| ≤ w₀`
  (`0 ≤ w₀ ≤ 5376 * R`), then
  `chartCurvatureScale (euclideanGraph v) a ≤ 1792 * K₁ + 870400 * √(w₀ / R) / R`.
* `cm1_corII31_sheet_curvature_bound`: clean Corollary II.3.1-R1 specialization yielding
  `Real.sqrt 2 * chartCurvatureScale (euclideanGraph v) a * r ≤ ε` from `K₁ ≤ ε / (6000 * r)`
  and `w₀ ≤ (ε / 10 ^ 7) ^ 2 * r` on `ball a (r / 4)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff

/-! ## Small-slope curvature bound -/

/-- A smooth minimal graph over `ball a R` with slope `‖utsMgGrad u z‖ ≤ ε` (`0 ≤ ε ≤ 1 / 3`)
has curvature scale `chartCurvatureScale (euclideanGraph u) a ≤ 512 * ε / R`. -/
theorem cm1_small_slope_curvature_bound {u : ℂ → ℝ} {a : ℂ} {R ε : ℝ}
    (hR : 0 < R) (hε : ε ≤ 1 / 3)
    (smooth : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a R, MinimalGraphEquation u z)
    (slope : ∀ z ∈ ball a R, ‖utsMgGrad u z‖ ≤ ε) :
    chartCurvatureScale (euclideanGraph u) a ≤ 512 * ε / R := by
  have h13 : ∀ z ∈ ball a R, ‖utsMgGrad u z‖ ≤ 1 / 3 := fun z hz => (slope z hz).trans hε
  have hosc : ∀ z ∈ ball a (R / 2), ‖utsMgGrad u z - utsMgGrad u a‖ ≤ 2 * ε := by
    intro z hz
    have hzR : z ∈ ball a R := ball_subset_ball (by linarith only [hR]) hz
    have haR : a ∈ ball a R := mem_ball_self hR
    calc ‖utsMgGrad u z - utsMgGrad u a‖
        ≤ ‖utsMgGrad u z‖ + ‖utsMgGrad u a‖ := norm_sub_le _ _
      _ ≤ ε + ε := add_le_add (slope z hzR) (slope a haR)
      _ = 2 * ε := by ring
  have hcurv := uts_mg_oscillation_curvature hR smooth minimal h13 hosc
  have heq : 256 * (2 * ε) / R = 512 * ε / R := by ring
  rwa [heq] at hcurv

/-! ## Gradient oscillation from curvature via polarization + MVT -/

/-- Helper: `utsMgGrad u` has derivative norm `≤ 14 * K` whenever `|∂²_d u| ≤ 7 * K` for all `‖d‖ ≤ 1`. -/
private theorem cm1_utsMgGrad_fderiv_norm_le {u : ℂ → ℝ} {y : ℂ} {K : ℝ}
    (hK : 0 ≤ K) (hu : ContDiffAt ℝ 2 u y)
    (hhess : ∀ d : ℂ, ‖d‖ ≤ 1 → |fderiv ℝ (fun x => fderiv ℝ u x d) y d| ≤ 7 * K) :
    DifferentiableAt ℝ (utsMgGrad u) y ∧ ‖fderiv ℝ (utsMgGrad u) y‖ ≤ 14 * K := by
  have hd1 : DifferentiableAt ℝ (fun x => fderiv ℝ u x 1) y :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hdI : DifferentiableAt ℝ (fun x => fderiv ℝ u x I) y :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  let L₁ : ℂ →L[ℝ] ℝ := fderiv ℝ (fun x => fderiv ℝ u x 1) y
  let L₂ : ℂ →L[ℝ] ℝ := fderiv ℝ (fun x => fderiv ℝ u x I) y
  let D : ℂ →L[ℝ] ℂ := L₁.smulRight (1 : ℂ) + L₂.smulRight I
  have hD : HasFDerivAt (utsMgGrad u) D y := by
    have h1 := hd1.hasFDerivAt.smul_const (1 : ℂ)
    have h2 := hdI.hasFDerivAt.smul_const I
    have hsum := h1.add h2
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    apply Complex.ext <;> simp [utsMgGrad]
  have hsym : L₁ I = L₂ 1 := by
    have h1 : L₁ I = fderiv ℝ (fderiv ℝ u) y I 1 := by
      have hf := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [show L₁ = fderiv ℝ (fun x => fderiv ℝ u x 1) y from rfl,
        (hf.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) y)).fderiv]
      simp
    have h2 : L₂ 1 = fderiv ℝ (fderiv ℝ u) y 1 I := by
      have hf := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [show L₂ = fderiv ℝ (fun x => fderiv ℝ u x I) y from rfl,
        (hf.hasFDerivAt.clm_apply (hasFDerivAt_const I y)).fderiv]
      simp
    rw [h1, h2]
    exact (hu.isSymmSndFDerivAt (by simp)).eq I 1
  -- Helper: expand `∂²_d u(y)` in terms of `L₁ 1, L₁ I, L₂ I`.
  have hexp (d : ℂ) : fderiv ℝ (fun x => fderiv ℝ u x d) y d =
      d.re ^ 2 * L₁ 1 + 2 * d.re * d.im * L₁ I + d.im ^ 2 * L₂ I := by
    have hsplit : (fun x => fderiv ℝ u x d) =
        fun x => d.re * fderiv ℝ u x 1 + d.im * fderiv ℝ u x I := by
      funext x
      simpa only [smul_eq_mul] using real_linear_complex_expansion (fderiv ℝ u x) d
    have hf : fderiv ℝ (fun x => fderiv ℝ u x d) y = d.re • L₁ + d.im • L₂ := by
      rw [hsplit]
      exact ((hd1.hasFDerivAt.const_mul d.re).add (hdI.hasFDerivAt.const_mul d.im)).fderiv
    rw [hf]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [real_linear_complex_expansion L₁ d, real_linear_complex_expansion L₂ d, hsym]
    simp only [smul_eq_mul]
    ring
  have hL11 : |L₁ 1| ≤ 7 * K := by
    have h := hhess 1 (by simp)
    rw [hexp 1] at h
    simpa using h
  have hL2I : |L₂ I| ≤ 7 * K := by
    have h := hhess I (by simp)
    rw [hexp I] at h
    simpa using h
  have hL1I : |L₁ I| ≤ 7 * K := by
    set s2 : ℝ := Real.sqrt 2
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let dp : ℂ := ⟨1 / s2, 1 / s2⟩
    let dm : ℂ := ⟨1 / s2, -(1 / s2)⟩
    have hdp_norm : ‖dp‖ ≤ 1 := by
      have hsq : ‖dp‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [dp]
        field_simp [hs2_pos.ne']
        nlinarith only [hs2_sq]
      nlinarith only [hsq, norm_nonneg dp]
    have hdm_norm : ‖dm‖ ≤ 1 := by
      have hsq : ‖dm‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [dm]
        field_simp [hs2_pos.ne']
        nlinarith only [hs2_sq]
      nlinarith only [hsq, norm_nonneg dm]
    have hp := hhess dp hdp_norm
    have hm := hhess dm hdm_norm
    rw [hexp dp] at hp
    rw [hexp dm] at hm
    have hsub : (dp.re ^ 2 * L₁ 1 + 2 * dp.re * dp.im * L₁ I + dp.im ^ 2 * L₂ I) -
        (dm.re ^ 2 * L₁ 1 + 2 * dm.re * dm.im * L₁ I + dm.im ^ 2 * L₂ I) = 2 * L₁ I := by
      dsimp only [dp, dm]
      field_simp [hs2_pos.ne']
      rw [hs2_sq]; ring
    have h2 : |2 * L₁ I| ≤ 14 * K := by
      rw [← hsub]
      exact (abs_sub _ _).trans (by linarith only [hp, hm])
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    linarith only [h2]
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hDv : D v = ⟨L₁ v, L₂ v⟩ := by
    apply Complex.ext <;> simp [D]
  rw [hDv]
  have h1 : |L₁ v| ≤ 7 * K * (|v.re| + |v.im|) := by
    rw [real_linear_complex_expansion L₁ v]
    simp only [smul_eq_mul]
    calc |v.re * L₁ 1 + v.im * L₁ I|
        ≤ |v.re * L₁ 1| + |v.im * L₁ I| := abs_add_le _ _
      _ = |v.re| * |L₁ 1| + |v.im| * |L₁ I| := by rw [abs_mul, abs_mul]
      _ ≤ |v.re| * (7 * K) + |v.im| * (7 * K) :=
          add_le_add (mul_le_mul_of_nonneg_left hL11 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hL1I (abs_nonneg _))
      _ = 7 * K * (|v.re| + |v.im|) := by ring
  have h2 : |L₂ v| ≤ 7 * K * (|v.re| + |v.im|) := by
    rw [real_linear_complex_expansion L₂ v]
    simp only [smul_eq_mul]
    calc |v.re * L₂ 1 + v.im * L₂ I|
        ≤ |v.re * L₂ 1| + |v.im * L₂ I| := abs_add_le _ _
      _ = |v.re| * |L₁ I| + |v.im| * |L₂ I| := by rw [abs_mul, abs_mul, hsym]
      _ ≤ |v.re| * (7 * K) + |v.im| * (7 * K) :=
          add_le_add (mul_le_mul_of_nonneg_left hL1I (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hL2I (abs_nonneg _))
      _ = 7 * K * (|v.re| + |v.im|) := by ring
  have hreim : (|v.re| + |v.im|) ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    have hsq : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq]
    nlinarith only [sq_nonneg (|v.re| - |v.im|), sq_abs v.re, sq_abs v.im]
  have hnorm_sq : ‖(⟨L₁ v, L₂ v⟩ : ℂ)‖ ^ 2 ≤ (14 * K * ‖v‖) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only
    have hs1 : L₁ v ^ 2 ≤ (7 * K * (|v.re| + |v.im|)) ^ 2 := by
      rw [← sq_abs (L₁ v)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : L₂ v ^ 2 ≤ (7 * K * (|v.re| + |v.im|)) ^ 2 := by
      rw [← sq_abs (L₂ v)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hmul : (7 * K) ^ 2 * (|v.re| + |v.im|) ^ 2 ≤ (7 * K) ^ 2 * (2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hreim (sq_nonneg _)
    nlinarith only [hs1, hs2, hmul]
  exact le_of_sq_le_sq hnorm_sq (by positivity)

/-- **Gradient oscillation from curvature bound on a disk**:
a smooth minimal graph over `ball a R` with `‖utsMgGrad u‖ ≤ 1 / 2` and
`chartCurvatureScale (euclideanGraph u) ≤ K` satisfies
`‖utsMgGrad u z - utsMgGrad u a‖ ≤ 14 * K * ‖z - a‖` for all `z ∈ ball a R`. -/
theorem cm1_graph_grad_oscillation_of_curvature {u : ℂ → ℝ} {a : ℂ} {R K : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K)
    (smooth : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a R, MinimalGraphEquation u z)
    (slope : ∀ z ∈ ball a R, ‖utsMgGrad u z‖ ≤ 1 / 2)
    (curv : ∀ z ∈ ball a R, chartCurvatureScale (euclideanGraph u) z ≤ K) :
    ∀ z ∈ ball a R, ‖utsMgGrad u z - utsMgGrad u a‖ ≤ 14 * K * ‖z - a‖ := by
  have hderiv : ∀ y ∈ ball a R,
      DifferentiableAt ℝ (utsMgGrad u) y ∧ ‖fderiv ℝ (utsMgGrad u) y‖ ≤ 14 * K := by
    intro y hy
    have hsm2 : ContDiffAt ℝ 2 u y := (smooth y hy).of_le (by norm_num)
    have hgsq : graphSlope u 1 y ^ 2 + graphSlope u I y ^ 2 ≤ 1 / 4 := by
      have h1 := slope y hy
      have h2 := uts_mg_grad_norm_sq u y
      change fderiv ℝ u y 1 ^ 2 + fderiv ℝ u y I ^ 2 ≤ 1 / 4
      nlinarith only [h1, h2, norm_nonneg (utsMgGrad u y)]
    refine cm1_utsMgGrad_fderiv_norm_le hK hsm2 fun d hd => ?_
    exact (minimal_graph_second_derivative_le_curvature hsm2 (minimal y hy) hgsq hd).trans
      (mul_le_mul_of_nonneg_left (curv y hy) (by norm_num))
  intro z hz
  exact (convex_ball a R).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hderiv y hy).1) (fun y hy => (hderiv y hy).2) (mem_ball_self hR) hz

/-! ## Gradient difference bound from vertical gap via Heinz + interpolation -/

/-- **Gradient difference bound from vertical gap**:
if two smooth minimal graphs `u₁, v` over `ball a R` have slopes `≤ 1 / 2` and satisfy
`|v - u₁| ≤ w₀` with `0 ≤ w₀ ≤ 5376 * R`, then for every `z ∈ ball a (R / 2)`:
`‖utsMgGrad v z - utsMgGrad u₁ z‖ ≤ 1700 * Real.sqrt (w₀ / R)`. -/
theorem cm1_diff_grad_bound_of_gap {u₁ v : ℂ → ℝ} {a : ℂ} {R w₀ : ℝ}
    (hR : 0 < R) (hw₀ : 0 ≤ w₀) (hw₀_le : w₀ ≤ 5376 * R)
    (smooth₁ : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u₁ z)
    (smoothV : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ v z)
    (minimal₁ : ∀ z ∈ ball a R, MinimalGraphEquation u₁ z)
    (minimalV : ∀ z ∈ ball a R, MinimalGraphEquation v z)
    (slope₁ : ∀ z ∈ ball a R, ‖utsMgGrad u₁ z‖ ≤ 1 / 2)
    (slopeV : ∀ z ∈ ball a R, ‖utsMgGrad v z‖ ≤ 1 / 2)
    (gap : ∀ z ∈ ball a R, |v z - u₁ z| ≤ w₀) :
    ∀ z ∈ ball a (R / 2), ‖utsMgGrad v z - utsMgGrad u₁ z‖ ≤ 1700 * Real.sqrt (w₀ / R) := by
  intro z hz
  by_cases hw0 : w₀ = 0
  · subst hw0
    have hzR : z ∈ ball a R := ball_subset_ball (by linarith only [hR]) hz
    have heq : v =ᶠ[𝓝 z] u₁ := by
      filter_upwards [isOpen_ball.mem_nhds hzR] with y hy
      have h0 := gap y hy
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    have hfd : fderiv ℝ v z = fderiv ℝ u₁ z := heq.fderiv_eq
    have hgr : utsMgGrad v z = utsMgGrad u₁ z := by
      unfold utsMgGrad; rw [hfd]
    rw [hgr, sub_self, norm_zero, zero_div, Real.sqrt_zero, mul_zero]
  have hw_pos : 0 < w₀ := lt_of_le_of_ne hw₀ (Ne.symm hw0)
  set H : ℝ := 172032 / R with hH_def
  have hH_pos : 0 < H := by rw [hH_def]; positivity
  set t : ℝ := Real.sqrt (2 * w₀ / H) with ht_def
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_le : t ≤ R / 4 := by
    have hsq : 2 * w₀ / H ≤ (R / 4) ^ 2 := by
      rw [hH_def, div_div_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 172032)]
      nlinarith only [hw₀_le, hR]
    calc t = Real.sqrt (2 * w₀ / H) := rfl
      _ ≤ Real.sqrt ((R / 4) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = R / 4 := Real.sqrt_sq (by positivity)
  have hseg (d : ℂ) (hd : ‖d‖ ≤ 1) : ∀ s ∈ Icc (0 : ℝ) t, z + s • d ∈ ball a (3 * R / 4) := by
    intro s hs
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hsd : ‖s • d‖ ≤ R / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖d‖ ≤ t * 1 := mul_le_mul hs.2 hd (norm_nonneg d) ht_pos.le
        _ ≤ R / 4 := by linarith only [ht_le]
    have htri : ‖z + s • d - a‖ ≤ ‖z - a‖ + ‖s • d‖ := by
      simpa [add_sub_right_comm] using norm_add_le (z - a) (s • d)
    linarith only [htri, hz, hsd]
  have hball_sub : ∀ y ∈ ball a (3 * R / 4), ball y (R / 4) ⊆ ball a R := by
    intro y hy x hx
    rw [mem_ball, dist_eq_norm] at hy hx ⊢
    have htri : ‖x - a‖ ≤ ‖x - y‖ + ‖y - a‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - a)
    linarith only [htri, hx, hy]
  have hdir (d : ℂ) (hd : ‖d‖ ≤ 1) :
      |fderiv ℝ v z d - fderiv ℝ u₁ z d| ≤ 2 * w₀ / t + H * t := by
    have hdiff_eq : fderiv ℝ (fun x => v x - u₁ x) z d = fderiv ℝ v z d - fderiv ℝ u₁ z d := by
      have h1 := ((smoothV z (ball_subset_ball (by linarith only [hR]) hz)).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((smooth₁ z (ball_subset_ball (by linarith only [hR]) hz)).differentiableAt (by simp)).hasFDerivAt
      have hsub : HasFDerivAt (fun x => v x - u₁ x) (fderiv ℝ v z - fderiv ℝ u₁ z) z := h1.sub h2
      rw [hsub.fderiv]; rfl
    rw [← hdiff_eq]
    refine planar_directional_derivative_interpolation (U := ball a (3 * R / 4))
      (fun y hy => ((smoothV y (ball_subset_ball (by linarith only [hR]) hy)).sub
        (smooth₁ y (ball_subset_ball (by linarith only [hR]) hy))).of_le (by norm_num))
      ht_pos (hseg d hd)
      (fun s hs => gap _ (ball_subset_ball (by linarith only [hR]) (hseg d hd s hs)))
      (fun s hs => ?_)
    set y := z + s • d
    have hy : y ∈ ball a (3 * R / 4) := hseg d hd s hs
    have hyR : y ∈ ball a R := ball_subset_ball (by linarith only [hR]) hy
    have hsub := hball_sub y hy
    have hgsq₁ : fderiv ℝ u₁ y 1 ^ 2 + fderiv ℝ u₁ y I ^ 2 ≤ 1 / 4 := by
      have h1 := slope₁ y hyR; have h2 := uts_mg_grad_norm_sq u₁ y
      nlinarith only [h1, h2, norm_nonneg (utsMgGrad u₁ y)]
    have hgsqV : fderiv ℝ v y 1 ^ 2 + fderiv ℝ v y I ^ 2 ≤ 1 / 4 := by
      have h1 := slopeV y hyR; have h2 := uts_mg_grad_norm_sq v y
      nlinarith only [h1, h2, norm_nonneg (utsMgGrad v y)]
    have hH1 := minimal_graph_second_derivative_heinz (by positivity : 0 < R / 4)
      (fun x hx => smooth₁ x (hsub hx)) (fun x hx => minimal₁ x (hsub hx)) hgsq₁ hd
    have hHV := minimal_graph_second_derivative_heinz (by positivity : 0 < R / 4)
      (fun x hx => smoothV x (hsub hx)) (fun x hx => minimalV x (hsub hx)) hgsqV hd
    have hev : (fun x => fderiv ℝ (fun w => v w - u₁ w) x d) =ᶠ[𝓝 y]
        fun x => fderiv ℝ v x d - fderiv ℝ u₁ x d := by
      filter_upwards [isOpen_ball.mem_nhds hyR] with x hx
      have h1 := ((smoothV x hx).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((smooth₁ x hx).differentiableAt (by simp)).hasFDerivAt
      have hsub' : HasFDerivAt (fun w => v w - u₁ w) (fderiv ℝ v x - fderiv ℝ u₁ x) x := h1.sub h2
      rw [hsub'.fderiv]; rfl
    have hdv : DifferentiableAt ℝ (fun x => fderiv ℝ v x d) y :=
      ((((smoothV y hyR).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hd1 : DifferentiableAt ℝ (fun x => fderiv ℝ u₁ x d) y :=
      ((((smooth₁ y hyR).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hsub2 : HasFDerivAt (fun x => fderiv ℝ v x d - fderiv ℝ u₁ x d)
        (fderiv ℝ (fun x => fderiv ℝ v x d) y - fderiv ℝ (fun x => fderiv ℝ u₁ x d) y) y :=
      hdv.hasFDerivAt.sub hd1.hasFDerivAt
    rw [hev.fderiv_eq, hsub2.fderiv]
    simp only [_root_.sub_apply]
    have hbd : 7 * (3072 / (R / 4)) + 7 * (3072 / (R / 4)) = H := by
      rw [hH_def]; field_simp [hR.ne']; ring
    exact (abs_sub _ _).trans (by linarith only [hH1, hHV, hbd])
  have hval : 2 * w₀ / t + H * t = 2 * Real.sqrt (2 * H * w₀) := by
    have ht_sq : t ^ 2 = 2 * w₀ / H := Real.sq_sqrt (by positivity)
    have h1 : 2 * w₀ / t = H * t := by
      rw [div_eq_iff ht_pos.ne']
      have h2 := congrArg (H * ·) ht_sq
      field_simp [hH_pos.ne'] at h2 ⊢
      linarith only [h2]
    rw [h1]
    have h3 : H * t = Real.sqrt (2 * H * w₀) := by
      have hsq : (H * t) ^ 2 = 2 * H * w₀ := by
        rw [mul_pow, ht_sq]; field_simp [hH_pos.ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]
    linarith only [h3]
  have hd1 := hdir 1 (by simp)
  have hdI := hdir I (by simp)
  rw [hval] at hd1 hdI
  have hnorm_sq : ‖utsMgGrad v z - utsMgGrad u₁ z‖ ^ 2 ≤ (1700 * Real.sqrt (w₀ / R)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [utsMgGrad, sub_re, sub_im]
    have hs1 : (fderiv ℝ v z 1 - fderiv ℝ u₁ z 1) ^ 2 ≤ (2 * Real.sqrt (2 * H * w₀)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
    have hsI : (fderiv ℝ v z I - fderiv ℝ u₁ z I) ^ 2 ≤ (2 * Real.sqrt (2 * H * w₀)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdI 2
    have hsq1 : (2 * Real.sqrt (2 * H * w₀)) ^ 2 = 8 * (172032 * (w₀ / R)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hH_def]; ring
    have hsq2 : (1700 * Real.sqrt (w₀ / R)) ^ 2 = 2890000 * (w₀ / R) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [hsq1] at hs1 hsI
    rw [hsq2]
    have hwr : 0 ≤ w₀ / R := by positivity
    nlinarith only [hs1, hsI, hwr]
  exact le_of_sq_le_sq hnorm_sq (by positivity)

/-! ## Curvature transfer from a barrier wall to a nearby trapped sheet -/

/-- **Curvature transfer from a curvature-controlled barrier wall `u₁` to a nearby sheet `v`**:
uses ONLY `uts_mg_oscillation_curvature`, polarization, and Heinz interpolation (no Schauder). -/
theorem cm1_trapped_sheet_curvature_of_wall {u₁ v : ℂ → ℝ} {a : ℂ} {R K₁ w₀ : ℝ}
    (hR : 0 < R) (hK₁ : 0 ≤ K₁) (hw₀ : 0 ≤ w₀) (hw₀_le : w₀ ≤ 5376 * R)
    (smooth₁ : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u₁ z)
    (smoothV : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ v z)
    (minimal₁ : ∀ z ∈ ball a R, MinimalGraphEquation u₁ z)
    (minimalV : ∀ z ∈ ball a R, MinimalGraphEquation v z)
    (slope₁ : ∀ z ∈ ball a R, ‖utsMgGrad u₁ z‖ ≤ 1 / 3)
    (slopeV : ∀ z ∈ ball a R, ‖utsMgGrad v z‖ ≤ 1 / 3)
    (curv₁ : ∀ z ∈ ball a R, chartCurvatureScale (euclideanGraph u₁) z ≤ K₁)
    (gap : ∀ z ∈ ball a R, |v z - u₁ z| ≤ w₀) :
    chartCurvatureScale (euclideanGraph v) a ≤
      1792 * K₁ + 870400 * Real.sqrt (w₀ / R) / R := by
  have h12₁ : ∀ z ∈ ball a R, ‖utsMgGrad u₁ z‖ ≤ 1 / 2 := fun z hz => (slope₁ z hz).trans (by norm_num)
  have h12V : ∀ z ∈ ball a R, ‖utsMgGrad v z‖ ≤ 1 / 2 := fun z hz => (slopeV z hz).trans (by norm_num)
  have hosc₁ := cm1_graph_grad_oscillation_of_curvature hR hK₁ smooth₁ minimal₁ h12₁ curv₁
  have hdiff := cm1_diff_grad_bound_of_gap hR hw₀ hw₀_le smooth₁ smoothV minimal₁ minimalV h12₁ h12V gap
  have hoscV : ∀ z ∈ ball a (R / 2),
      ‖utsMgGrad v z - utsMgGrad v a‖ ≤ 7 * K₁ * R + 3400 * Real.sqrt (w₀ / R) := by
    intro z hz
    have hzR : z ∈ ball a R := ball_subset_ball (by linarith only [hR]) hz
    have ha2 : a ∈ ball a (R / 2) := mem_ball_self (half_pos hR)
    have hza : ‖z - a‖ ≤ R / 2 := by simpa [dist_eq_norm] using (mem_ball.mp hz).le
    have hsplit : utsMgGrad v z - utsMgGrad v a =
        (utsMgGrad v z - utsMgGrad u₁ z) + (utsMgGrad u₁ z - utsMgGrad u₁ a) +
          (utsMgGrad u₁ a - utsMgGrad v a) := by ring
    rw [hsplit]
    have ht1 : ‖utsMgGrad v z - utsMgGrad u₁ z‖ ≤ 1700 * Real.sqrt (w₀ / R) := hdiff z hz
    have ht2 : ‖utsMgGrad u₁ z - utsMgGrad u₁ a‖ ≤ 7 * K₁ * R := by
      calc ‖utsMgGrad u₁ z - utsMgGrad u₁ a‖
          ≤ 14 * K₁ * ‖z - a‖ := hosc₁ z hzR
        _ ≤ 14 * K₁ * (R / 2) := mul_le_mul_of_nonneg_left hza (by positivity)
        _ = 7 * K₁ * R := by ring
    have ht3 : ‖utsMgGrad u₁ a - utsMgGrad v a‖ ≤ 1700 * Real.sqrt (w₀ / R) := by
      rw [norm_sub_rev]; exact hdiff a ha2
    have htri : ‖(utsMgGrad v z - utsMgGrad u₁ z) + (utsMgGrad u₁ z - utsMgGrad u₁ a) +
        (utsMgGrad u₁ a - utsMgGrad v a)‖ ≤
        ‖utsMgGrad v z - utsMgGrad u₁ z‖ + ‖utsMgGrad u₁ z - utsMgGrad u₁ a‖ +
          ‖utsMgGrad u₁ a - utsMgGrad v a‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [htri, ht1, ht2, ht3]
  have hcurv := uts_mg_oscillation_curvature hR smoothV minimalV slopeV hoscV
  have hsimp : 256 * (7 * K₁ * R + 3400 * Real.sqrt (w₀ / R)) / R =
      1792 * K₁ + 870400 * Real.sqrt (w₀ / R) / R := by
    field_simp [hR.ne']; ring
  rwa [hsimp] at hcurv

/-- **Corollary II.3.1-R1 curvature specialization**:
if `u₁, v` are smooth minimal graphs on `ball a (r / 4)` with slopes `≤ 1 / 3`,
`chartCurvatureScale (euclideanGraph u₁) ≤ ε / (6000 * r)`, and
`|v - u₁| ≤ w₀ ≤ (ε / 10 ^ 8) ^ 2 * r` (with `0 < ε ≤ 1`), then
`Real.sqrt 2 * chartCurvatureScale (euclideanGraph v) a * r ≤ ε`. -/
theorem cm1_corII31_sheet_curvature_bound {u₁ v : ℂ → ℝ} {a : ℂ} {r ε w₀ : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1) (hw₀ : 0 ≤ w₀)
    (hw₀_le : w₀ ≤ (ε / 10 ^ 8) ^ 2 * r)
    (smooth₁ : ∀ z ∈ ball a (r / 4), ContDiffAt ℝ ∞ u₁ z)
    (smoothV : ∀ z ∈ ball a (r / 4), ContDiffAt ℝ ∞ v z)
    (minimal₁ : ∀ z ∈ ball a (r / 4), MinimalGraphEquation u₁ z)
    (minimalV : ∀ z ∈ ball a (r / 4), MinimalGraphEquation v z)
    (slope₁ : ∀ z ∈ ball a (r / 4), ‖utsMgGrad u₁ z‖ ≤ 1 / 3)
    (slopeV : ∀ z ∈ ball a (r / 4), ‖utsMgGrad v z‖ ≤ 1 / 3)
    (curv₁ : ∀ z ∈ ball a (r / 4), chartCurvatureScale (euclideanGraph u₁) z ≤ ε / (6000 * r))
    (gap : ∀ z ∈ ball a (r / 4), |v z - u₁ z| ≤ w₀) :
    Real.sqrt 2 * chartCurvatureScale (euclideanGraph v) a * r ≤ ε := by
  have hw_small : w₀ ≤ 5376 * (r / 4) := by
    have hsq : (ε / 10 ^ 8) ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
    nlinarith only [hw₀_le, hsq, hr]
  have hcurv := cm1_trapped_sheet_curvature_of_wall (by positivity : 0 < r / 4)
    (by positivity) hw₀ hw_small smooth₁ smoothV minimal₁ minimalV slope₁ slopeV curv₁ gap
  have hsqrt_le : Real.sqrt (w₀ / (r / 4)) ≤ 2 * (ε / 10 ^ 8) := by
    have h1 : w₀ / (r / 4) ≤ (2 * (ε / 10 ^ 8)) ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < r / 4)]
      linarith only [hw₀_le]
    calc Real.sqrt (w₀ / (r / 4))
        ≤ Real.sqrt ((2 * (ε / 10 ^ 8)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * (ε / 10 ^ 8) := Real.sqrt_sq (by positivity)
  have hcurv_r : chartCurvatureScale (euclideanGraph v) a * r ≤ (996 / 1000 : ℝ) * ε / (3 / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hcurv hr.le
    have h1 : (1792 * (ε / (6000 * r)) + 870400 * Real.sqrt (w₀ / (r / 4)) / (r / 4)) * r =
        1792 / 6000 * ε + 3481600 * Real.sqrt (w₀ / (r / 4)) := by
      field_simp [hr.ne']; ring
    rw [h1] at hmul
    linarith only [hmul, hsqrt_le, hε]
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  have hc0 : 0 ≤ chartCurvatureScale (euclideanGraph v) a * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  calc Real.sqrt 2 * chartCurvatureScale (euclideanGraph v) a * r
      = Real.sqrt 2 * (chartCurvatureScale (euclideanGraph v) a * r) := by ring
    _ ≤ (3 / 2) * ((996 / 1000 : ℝ) * ε / (3 / 2)) :=
        mul_le_mul hsq2 hcurv_r hc0 (by norm_num)
    _ ≤ ε := by linarith only [hε]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_small_slope_curvature_bound
#print axioms TwoAxisHelicoid.cm1_graph_grad_oscillation_of_curvature
#print axioms TwoAxisHelicoid.cm1_diff_grad_bound_of_gap
#print axioms TwoAxisHelicoid.cm1_trapped_sheet_curvature_of_wall
#print axioms TwoAxisHelicoid.cm1_corII31_sheet_curvature_bound
