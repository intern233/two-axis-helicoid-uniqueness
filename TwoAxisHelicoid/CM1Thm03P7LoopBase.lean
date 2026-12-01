import TwoAxisHelicoid.SpacerThm03
import TwoAxisHelicoid.CM1SpacerCorII31Sector

/-!
# CM I Theorem 0.3 P7 Rerouting-Loop Geometry Helpers (`CM1Thm03P7LoopBase`)

Factored geometric, sector-log, Lipschitz, and domain-inclusion lemmas for the 8-sector P7
rerouting-loop contradiction (`CM1Thm03P7Loop`):

1. Elementary angle / `cm1SectorLog` / variation bounds (`cm1_p7_abs_arg_lt_pi_div_two`,
   `cm1_p7_abs_arg_lt_pi_div_three`, `cm1_p7_sectorLog_eq_of_close`, `cm1_p7_exp_sub_norm_le`,
   `cm1_p7_sectorLog_lip_and_smooth`, `cm1_p7_vertical_log_variation`,
   `cm1_p7_radial_log_variation`).
2. Normalized 8-sector P7 geometry definitions (`cm1P7WS`, `cm1P7ThetaSec`, `cm1P7URad`,
   `cm1P7U`, `cm1P7VRad`, `cm1P7V`) and their openness / sector-log inclusion / Lipschitz
   variation lemmas (`cm1_p7_S_props`, `cm1_p7_sector_props`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix

/-! ## 1. Elementary sector-log, angle, and Lipschitz helpers -/

theorem cm1_p7_abs_arg_lt_pi_div_two {z : ℂ} (hre : 0 < z.re) :
    |Complex.arg z| < Real.pi / 2 := by
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
  have hcos_pos : 0 < Real.cos (Complex.arg z) := by
    rw [Complex.cos_arg hz_ne]
    exact div_pos hre (norm_pos_iff.mpr hz_ne)
  have hle : |Complex.arg z| ≤ Real.pi := Complex.abs_arg_le_pi z
  by_contra hnot
  push Not at hnot
  have hcos_le : Real.cos |Complex.arg z| ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hnot (hle.trans (by linarith only [Real.pi_pos]))
  rw [Real.cos_abs] at hcos_le
  linarith only [hcos_pos, hcos_le]

theorem cm1_p7_abs_arg_lt_pi_div_three {z : ℂ} (hre : 0 < z.re) (him : |z.im| < z.re) :
    |Complex.arg z| < Real.pi / 3 := by
  have hne : z ≠ 0 := fun h0 => by rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hnorm_lt : ‖z‖ < 2 * z.re := by
    have hsq : ‖z‖ ^ 2 < (2 * z.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him_sq : z.im ^ 2 < z.re ^ 2 := by
        rw [← sq_abs z.im]
        exact pow_lt_pow_left₀ him (abs_nonneg _) (by norm_num)
      nlinarith only [him_sq, hre]
    nlinarith only [hsq, hz_pos, hre]
  have hcos_gt : Real.cos (Real.pi / 3) < Real.cos |Complex.arg z| := by
    rw [Real.cos_pi_div_three, Real.cos_abs, Complex.cos_arg hne]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hz_pos]
    linarith only [hnorm_lt]
  exact Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith only [Real.pi_pos]⟩
    ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ |>.mp hcos_gt

theorem cm1_p7_sectorLog_eq_of_close {θ₁ θ₂ : ℝ} {z : ℂ}
    (h₁ : 0 < (z * Complex.exp (-((θ₁ : ℂ) * I))).re)
    (h₂ : 0 < (z * Complex.exp (-((θ₂ : ℂ) * I))).re)
    (hclose : |θ₂ - θ₁| < Real.pi) :
    cm1SectorLog θ₁ z = cm1SectorLog θ₂ z := by
  set w₁ := cm1SectorLog θ₁ z
  set w₂ := cm1SectorLog θ₂ z
  have hre : w₁.re = w₂.re := by rw [cm1_sectorLog_re, cm1_sectorLog_re]
  have hexp : Complex.exp (w₂ - w₁) = 1 := by
    rw [Complex.exp_sub, cm1_sectorLog_exp h₂, cm1_sectorLog_exp h₁, div_self]
    intro h0; rw [h0, zero_mul, zero_re] at h₁; exact lt_irrefl 0 h₁
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have him_eq : w₂.im - w₁.im = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [mul_comm] using this
  have ha₁ : |w₁.im - θ₁| < Real.pi / 2 := by
    rw [cm1_sectorLog_im, add_sub_cancel_left]; exact cm1_p7_abs_arg_lt_pi_div_two h₁
  have ha₂ : |w₂.im - θ₂| < Real.pi / 2 := by
    rw [cm1_sectorLog_im, add_sub_cancel_left]; exact cm1_p7_abs_arg_lt_pi_div_two h₂
  have hdiff : |w₂.im - w₁.im| < 2 * Real.pi := by
    have htri1 := abs_add_le (w₂.im - θ₂) (θ₂ - w₁.im)
    have htri2 := abs_add_le (θ₂ - θ₁) (θ₁ - w₁.im)
    have hs1 : (w₂.im - θ₂) + (θ₂ - w₁.im) = w₂.im - w₁.im := by ring
    have hs2 : (θ₂ - θ₁) + (θ₁ - w₁.im) = θ₂ - w₁.im := by ring
    rw [hs1] at htri1; rw [hs2] at htri2; rw [abs_sub_comm θ₁ w₁.im] at htri2
    linarith only [htri1, htri2, ha₁, ha₂, hclose]
  rw [him_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff
  have hk_lt : |(k : ℝ)| < 1 := by nlinarith only [hdiff, Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_int : |k| < 1 := by exact_mod_cast hk_lt
    have := abs_lt.mp hk_int; omega
  apply Complex.ext
  · exact hre
  · rw [hk0, Int.cast_zero, zero_mul] at him_eq; linarith only [him_eq]

theorem cm1_p7_exp_sub_norm_le (t₁ t₂ : ℝ) :
    ‖Complex.exp ((t₁ : ℂ) * I) - Complex.exp ((t₂ : ℂ) * I)‖ ≤ |t₁ - t₂| := by
  set x : ℝ := t₁ - t₂
  have h1 : Complex.exp ((t₁ : ℂ) * I) - Complex.exp ((t₂ : ℂ) * I) =
      Complex.exp ((t₂ : ℂ) * I) * (Complex.exp ((x : ℂ) * I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; dsimp [x]; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp ((x : ℂ) * I) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I]
    simp only [sub_re, add_re, Complex.cos_ofReal_re, mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self,
      add_zero, one_re, sub_im, add_im, Complex.cos_ofReal_im, mul_im, one_im, zero_add]
    have hcs := Real.cos_sq_add_sin_sq x
    have hhalf := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at hhalf
    have hs2 := Real.cos_sq_add_sin_sq (x / 2)
    have hsin := Real.abs_sin_le_abs (x := x / 2)
    have hsin_sq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    nlinarith only [hcs, hhalf, hs2, hsin_sq]
  exact le_of_sq_le_sq hsq (abs_nonneg x)

theorem cm1_p7_sectorLog_lip_and_smooth
    {u_log : ℂ → ℝ} {r_lo r_hi α τ : ℝ} {m : ℕ}
    (hr_lo : 0 < r_lo) (hτ0 : 0 ≤ τ)
    (hsmooth : ∀ w ∈ almostFlatLogRegion r_lo r_hi α m, ContDiffAt ℝ ∞ u_log w)
    (hgrad : ∀ w ∈ almostFlatLogRegion r_lo r_hi α m,
      fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2 ≤ τ ^ 2 * Real.exp (2 * w.re))
    {c : ℂ} {θ_a : ℝ} {W : Set ℂ}
    (hre_pos : ∀ z ∈ W, 0 < ((z - c) * Complex.exp (-((θ_a : ℂ) * I))).re)
    (hmem : ∀ z ∈ W, cm1SectorLog θ_a (z - c) ∈ almostFlatLogRegion r_lo r_hi α m) :
    let v : ℂ → ℝ := fun z => u_log (cm1SectorLog θ_a (z - c))
    (∀ z ∈ W, ContDiffAt ℝ ∞ v z) ∧
    (∀ z ∈ W, ∀ d : ℂ, |fderiv ℝ v z d| ≤ τ * ‖d‖) ∧
    (∀ x ρ, closedBall x ρ ⊆ W → ∀ z ∈ closedBall x ρ, |v z - v x| ≤ τ * ‖z - x‖) := by
  intro v
  have hsm : ∀ z ∈ W, ContDiffAt ℝ ∞ v z := fun z hz => by
    have hsub : ContDiffAt ℝ ∞ (fun w : ℂ => w - c) z := contDiff_id.sub contDiff_const |>.contDiffAt
    have hlog : ContDiffAt ℝ ∞ (fun w : ℂ => cm1SectorLog θ_a (w - c)) z := by
      simpa only [Function.comp_def] using (cm1_sectorLog_contDiffAt (hre_pos z hz)).comp z hsub
    simpa only [v, Function.comp_def] using (hsmooth _ (hmem z hz)).comp z hlog
  have hdir : ∀ z ∈ W, ∀ d : ℂ, |fderiv ℝ v z d| ≤ τ * ‖d‖ := fun z hz d => by
    set w := cm1SectorLog θ_a (z - c)
    have hw := hmem z hz
    have hzc_pos : 0 < ‖z - c‖ := by
      have h1 := Real.exp_lt_exp.mpr hw.1
      rw [cm1_sectorLog_re, Real.exp_log hr_lo] at h1
      have hne : z - c ≠ 0 := fun h0 => by
        have h := hre_pos z hz; rw [h0, zero_mul, zero_re] at h; exact lt_irrefl 0 h
      rw [Real.exp_log (norm_pos_iff.mpr hne)] at h1
      exact hr_lo.trans h1
    have hdu := (hsmooth w hw).differentiableAt (by simp)
    have hsub_fd : HasFDerivAt (fun y : ℂ => y - c) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).sub_const c
    have hlog_fd : HasFDerivAt (fun y : ℂ => cm1SectorLog θ_a (y - c))
        (((ContinuousLinearMap.toSpanSingleton ℂ (z - c)⁻¹).restrictScalars ℝ).comp
          (ContinuousLinearMap.id ℝ ℂ)) z := by
      simpa only [Function.comp_def] using (cm1_sectorLog_hasFDerivAt (hre_pos z hz)).comp z hsub_fd
    have hfd_eq : fderiv ℝ v z d = fderiv ℝ u_log w (d * (z - c)⁻¹) := by
      have hcomp := (hdu.hasFDerivAt.comp z hlog_fd).fderiv
      have := congrArg (fun L : ℂ →L[ℝ] ℝ => L d) hcomp
      simpa only [v, Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using this
    have hg := hgrad w hw
    have hexp_sq : Real.exp (2 * w.re) = ‖z - c‖ ^ 2 := by
      rw [cm1_sectorLog_re, show 2 * Real.log ‖z - c‖ = Real.log ‖z - c‖ + Real.log ‖z - c‖ by ring,
        Real.exp_add, Real.exp_log hzc_pos, sq]
    rw [hexp_sq] at hg
    rw [hfd_eq]
    set k : ℂ := d * (z - c)⁻¹
    have hexp := real_linear_complex_expansion (fderiv ℝ u_log w) k
    simp only [smul_eq_mul] at hexp; rw [hexp]
    apply abs_le_of_sq_le_sq _ (by positivity)
    have hksq : k.re ^ 2 + k.im ^ 2 = ‖k‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hknorm : ‖k‖ * ‖z - c‖ = ‖d‖ := by
      dsimp only [k]; rw [norm_mul, norm_inv, mul_assoc, inv_mul_cancel₀ hzc_pos.ne', mul_one]
    have hcs : (k.re * fderiv ℝ u_log w 1 + k.im * fderiv ℝ u_log w I) ^ 2 ≤
        ‖k‖ ^ 2 * (fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2) := by
      rw [← hksq]; nlinarith only [sq_nonneg (k.re * fderiv ℝ u_log w I - k.im * fderiv ℝ u_log w 1)]
    have hmul : ‖k‖ ^ 2 * (fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2) ≤ (τ * ‖d‖) ^ 2 := by
      calc ‖k‖ ^ 2 * (fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2)
          ≤ ‖k‖ ^ 2 * (τ ^ 2 * ‖z - c‖ ^ 2) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
        _ = (τ * (‖k‖ * ‖z - c‖)) ^ 2 := by ring
        _ = (τ * ‖d‖) ^ 2 := by rw [hknorm]
    exact hcs.trans hmul
  have hlip : ∀ x ρ, closedBall x ρ ⊆ W → ∀ z ∈ closedBall x ρ, |v z - v x| ≤ τ * ‖z - x‖ := by
    intro x ρ hsub z hz
    by_cases hρ : ρ < 0
    · exfalso; rw [mem_closedBall] at hz; linarith [dist_nonneg (x := z) (y := x)]
    have hx : x ∈ closedBall x ρ := mem_closedBall_self (not_lt.mp hρ)
    simpa only [Real.norm_eq_abs] using
      (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le (f := v)
        (fun y hy => (hsm y (hsub hy)).differentiableAt (by simp))
        (fun y hy => ContinuousLinearMap.opNorm_le_bound _ hτ0 fun d => by
          simpa only [Real.norm_eq_abs] using hdir y (hsub hy) d) hx hz
  exact ⟨hsm, hdir, hlip⟩

theorem cm1_p7_vertical_log_variation
    {u_log : ℂ → ℝ} {r_lo r_hi α τ : ℝ} {m : ℕ}
    (hτ0 : 0 ≤ τ)
    (hsmooth : ∀ w ∈ almostFlatLogRegion r_lo r_hi α m, ContDiffAt ℝ ∞ u_log w)
    (hgrad : ∀ w ∈ almostFlatLogRegion r_lo r_hi α m,
      fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2 ≤ τ ^ 2 * Real.exp (2 * w.re))
    {r t₁ t₂ : ℝ} (hr : 0 < r) (ht : t₁ ≤ t₂)
    (hin : ∀ t ∈ Icc t₁ t₂, (Real.log r : ℂ) + (t : ℂ) * I ∈ almostFlatLogRegion r_lo r_hi α m) :
    |u_log ((Real.log r : ℂ) + (t₂ : ℂ) * I) - u_log ((Real.log r : ℂ) + (t₁ : ℂ) * I)| ≤
      τ * r * (t₂ - t₁) := by
  let f : ℝ → ℝ := fun t => u_log ((Real.log r : ℂ) + (t : ℂ) * I)
  have hfd : ∀ t ∈ Icc t₁ t₂, HasDerivAt f (fderiv ℝ u_log ((Real.log r : ℂ) + (t : ℂ) * I) I) t :=
    fun t ht_m => by
      have hlin : HasDerivAt (fun s : ℝ => (Real.log r : ℂ) + (s : ℂ) * I) I t := by
        simpa [one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (Real.log r : ℂ)
      simpa only [f, Function.comp_def] using
        ((hsmooth _ (hin t ht_m)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hlin
  have hbd : ∀ t ∈ Icc t₁ t₂, ‖deriv f t‖ ≤ τ * r := fun t ht_m => by
    rw [Real.norm_eq_abs, (hfd t ht_m).deriv]
    have hg := hgrad _ (hin t ht_m)
    have hre : ((Real.log r : ℂ) + (t : ℂ) * I).re = Real.log r := by simp
    rw [hre, show 2 * Real.log r = Real.log r + Real.log r by ring, Real.exp_add, Real.exp_log hr] at hg
    have hnn := sq_nonneg (fderiv ℝ u_log ((Real.log r : ℂ) + (t : ℂ) * I) 1)
    exact abs_le_of_sq_le_sq (by nlinarith only [hg, hnn]) (mul_nonneg hτ0 hr.le)
  have hmv := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_deriv_le
    (fun t ht_m => (hfd t ht_m).differentiableAt) hbd (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hmv
  exact hmv

theorem cm1_p7_radial_log_variation
    {u_log : ℂ → ℝ} {r_lo r_hi α τ : ℝ} {m : ℕ}
    (hτ0 : 0 ≤ τ)
    (hsmooth : ∀ w ∈ almostFlatLogRegion r_lo r_hi α m, ContDiffAt ℝ ∞ u_log w)
    (hgrad : ∀ w ∈ almostFlatLogRegion r_lo r_hi α m,
      fderiv ℝ u_log w 1 ^ 2 + fderiv ℝ u_log w I ^ 2 ≤ τ ^ 2 * Real.exp (2 * w.re))
    {r₁ r₂ θ : ℝ} (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₂)
    (hin : ∀ r ∈ Icc r₁ r₂, (Real.log r : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r_lo r_hi α m) :
    |u_log ((Real.log r₂ : ℂ) + (θ : ℂ) * I) - u_log ((Real.log r₁ : ℂ) + (θ : ℂ) * I)| ≤
      τ * (r₂ - r₁) := by
  let f : ℝ → ℝ := fun r => u_log ((Real.log r : ℂ) + (θ : ℂ) * I)
  have hfd : ∀ r ∈ Icc r₁ r₂,
      HasDerivAt f (fderiv ℝ u_log ((Real.log r : ℂ) + (θ : ℂ) * I) 1 * r⁻¹) r := fun r hr_m => by
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr_m.1
    have hlog : HasDerivAt (fun s : ℝ => (Real.log s : ℂ) + (θ : ℂ) * I) ((r⁻¹ : ℝ) : ℂ) r := by
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (Real.hasDerivAt_log hr_pos.ne')).add_const ((θ : ℂ) * I)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h1
    have hcomp := ((hsmooth _ (hin r hr_m)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hlog
    have hsm : fderiv ℝ u_log ((Real.log r : ℂ) + (θ : ℂ) * I) ((r⁻¹ : ℝ) : ℂ) =
        fderiv ℝ u_log ((Real.log r : ℂ) + (θ : ℂ) * I) 1 * r⁻¹ := by
      rw [show ((r⁻¹ : ℝ) : ℂ) = r⁻¹ • (1 : ℂ) by simp [Complex.real_smul], map_smul, smul_eq_mul, mul_comm]
    simpa only [f, Function.comp_def, hsm] using hcomp
  have hbd : ∀ r ∈ Icc r₁ r₂, ‖deriv f r‖ ≤ τ := fun r hr_m => by
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr_m.1
    rw [Real.norm_eq_abs, (hfd r hr_m).deriv, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
    have hg := hgrad _ (hin r hr_m)
    have hre : ((Real.log r : ℂ) + (θ : ℂ) * I).re = Real.log r := by simp
    rw [hre, show 2 * Real.log r = Real.log r + Real.log r by ring, Real.exp_add, Real.exp_log hr_pos] at hg
    have hnn := sq_nonneg (fderiv ℝ u_log ((Real.log r : ℂ) + (θ : ℂ) * I) I)
    have h1 : |fderiv ℝ u_log ((Real.log r : ℂ) + (θ : ℂ) * I) 1| ≤ τ * r :=
      abs_le_of_sq_le_sq (by nlinarith only [hg, hnn]) (mul_nonneg hτ0 hr_pos.le)
    calc |fderiv ℝ u_log ((Real.log r : ℂ) + (θ : ℂ) * I) 1| * r⁻¹
        ≤ (τ * r) * r⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hr_pos).le
      _ = τ := mul_inv_cancel_right₀ hr_pos.ne' τ
  have hmv := (convex_Icc r₁ r₂).norm_image_sub_le_of_norm_deriv_le
    (fun r hr_m => (hfd r hr_m).differentiableAt) hbd (left_mem_Icc.mpr hrr) (right_mem_Icc.mpr hrr)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrr)] at hmv
  exact hmv

/-! ## 2. Normalized 8-sector P7 geometry definitions & domain properties -/

def cm1P7WS (c₃ ζ : ℝ) : Set ℂ :=
  {w : ℂ | w.re < ζ - c₃ * ζ / 96 ∧ ‖w - (ζ : ℂ)‖ < (146 / 100 : ℝ) * ζ}

def cm1P7ThetaSec (θ_top : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then θ_top
  else if i ≤ 6 then θ_top + ((2 * (i - 1) + 1 : ℕ) : ℝ) * (Real.pi / 6)
  else θ_top + 2 * Real.pi

def cm1P7URad (c₃ ζ d₃ r₀ : ℝ) : Set ℂ :=
  cm1PolarSector (5 * d₃ * r₀) ((11 / 10 : ℝ) * ζ) 0 (Real.pi / 3) ∩ cm1P7WS c₃ ζ

def cm1P7U (c₃ ζ d₃ r₀ : ℝ) (i : ℕ) : Set ℂ :=
  if i = 0 ∨ 7 ≤ i then cm1P7URad c₃ ζ d₃ r₀
  else cm1PolarSector (5 * d₃ * r₀) ((46 / 100 : ℝ) * ζ)
    (((2 * (i - 1) + 1 : ℕ) : ℝ) * (Real.pi / 6)) (Real.pi / 3)

def cm1P7VRad (c₃ ζ : ℝ) : Set ℂ :=
  segment ℝ (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) ((ζ - c₃ * ζ / 24 : ℝ) : ℂ)

def cm1P7V (c₃ ζ : ℝ) (i : ℕ) : Set ℂ :=
  if i = 0 ∨ 7 ≤ i then cm1P7VRad c₃ ζ
  else (fun t : ℝ => (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) ''
    Icc (((i - 1 : ℕ) : ℝ) * (Real.pi / 3)) ((i : ℝ) * (Real.pi / 3))

theorem cm1_p7_WS_isOpen (c₃ ζ : ℝ) : IsOpen (cm1P7WS c₃ ζ) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

theorem cm1_p7_thetaSec_exp {θ_top : ℝ} (hθtop_exp : Complex.exp ((θ_top : ℂ) * I) = 1)
    {i : ℕ} (_hi : i ≤ 7) :
    Complex.exp ((cm1P7ThetaSec θ_top i : ℂ) * I) =
      if i = 0 ∨ 7 ≤ i then 1
      else Complex.exp (((((2 * (i - 1) + 1 : ℕ) : ℝ) * (Real.pi / 6) : ℝ) : ℂ) * I) := by
  by_cases h0 : i = 0
  · simp [cm1P7ThetaSec, h0, hθtop_exp]
  · by_cases h7 : 7 ≤ i
    · have hnot6 : ¬ i ≤ 6 := by omega
      simp only [cm1P7ThetaSec, h0, hnot6, h7, ↓reduceIte, or_true]
      rw [show ((θ_top + 2 * Real.pi : ℝ) : ℂ) * I = (θ_top : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, hθtop_exp, Complex.exp_two_pi_mul_I, mul_one]
    · have h6 : i ≤ 6 := by omega
      simp only [cm1P7ThetaSec, h0, h6, h7, ↓reduceIte, or_self]
      rw [show ((θ_top + ((2 * (i - 1) + 1 : ℕ) : ℝ) * (Real.pi / 6) : ℝ) : ℂ) * I =
        (θ_top : ℂ) * I + ((((2 * (i - 1) + 1 : ℕ) : ℝ) * (Real.pi / 6) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_add, hθtop_exp, one_mul]

theorem cm1_p7_sector_props
    {c₃ ζ d₃ r₀ r_G_in r_G_out α_G θ_top : ℝ} {m_G : ℕ}
    (hc₃le : c₃ ≤ 1) (hζ : 0 < ζ) (hd₃r₀ : 0 < d₃ * r₀)
    (hrGin : 0 < r_G_in) (hrGin_le : r_G_in ≤ 5 * d₃ * r₀) (hrGout : (11 / 10 : ℝ) * ζ ≤ r_G_out)
    (hθtop_exp : Complex.exp ((θ_top : ℂ) * I) = 1)
    (hθtop_lo : α_G + Real.pi / 3 ≤ θ_top)
    (hθtop_hi : θ_top + 2 * Real.pi + Real.pi / 3 ≤ α_G + 2 * Real.pi * (m_G : ℝ))
    {i : ℕ} (hi : i ≤ 7) :
    IsOpen (cm1P7U c₃ ζ d₃ r₀ i) ∧ cm1P7U c₃ ζ d₃ r₀ i ⊆ cm1P7WS c₃ ζ ∧
    (∀ w ∈ cm1P7U c₃ ζ d₃ r₀ i, 0 < (w * Complex.exp (-((cm1P7ThetaSec θ_top i : ℂ) * I))).re) ∧
    (∀ w ∈ cm1P7U c₃ ζ d₃ r₀ i,
      cm1SectorLog (cm1P7ThetaSec θ_top i) w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_lo_i : α_G + Real.pi / 3 ≤ cm1P7ThetaSec θ_top i := by
    dsimp only [cm1P7ThetaSec]
    split_ifs
    · exact hθtop_lo
    · have hnn : (0 : ℝ) ≤ ((2 * (i - 1) + 1 : ℕ) : ℝ) * (Real.pi / 6) := by positivity
      linarith only [hθtop_lo, hnn]
    · linarith only [hθtop_lo, hpi]
  have hθ_hi_i : cm1P7ThetaSec θ_top i + Real.pi / 3 ≤ α_G + 2 * Real.pi * (m_G : ℝ) := by
    dsimp only [cm1P7ThetaSec]
    split_ifs with h0 h6
    · linarith only [hθtop_hi, hpi]
    · have hle11 : ((2 * (i - 1) + 1 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (show 2 * (i - 1) + 1 ≤ 11 by omega)
      nlinarith only [hθtop_hi, hle11, hpi]
    · exact hθtop_hi
  by_cases hend : i = 0 ∨ 7 ≤ i
  · have hUi : cm1P7U c₃ ζ d₃ r₀ i = cm1P7URad c₃ ζ d₃ r₀ := by simp only [cm1P7U, hend, ↓reduceIte]
    have hexp_i : Complex.exp ((cm1P7ThetaSec θ_top i : ℂ) * I) = 1 := by
      rw [cm1_p7_thetaSec_exp hθtop_exp hi]; simp only [hend, ↓reduceIte]
    have hrot_i : ∀ w : ℂ, w * Complex.exp (-((cm1P7ThetaSec θ_top i : ℂ) * I)) =
        w * Complex.exp (-(((0 : ℝ) : ℂ) * I)) := fun w => by
      rw [Complex.exp_neg, hexp_i]; simp
    refine ⟨hUi ▸ (cm1_polarSector_isOpen _ _ _ _).inter (cm1_p7_WS_isOpen c₃ ζ),
      fun w hw => by rw [hUi] at hw; exact hw.2,
      fun w hw => by rw [hUi] at hw; rw [hrot_i]; exact hw.1.2.2.1,
      fun w hw => ?_⟩
    rw [hUi] at hw
    have hsec := hw.1
    have harg_lt : |Complex.arg (w * Complex.exp (-((cm1P7ThetaSec θ_top i : ℂ) * I)))| < Real.pi / 3 := by
      rw [hrot_i]; exact hsec.2.2.2
    have harg := abs_lt.mp harg_lt
    exact ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log hrGin (lt_of_le_of_lt hrGin_le hsec.1),
      by rw [cm1_sectorLog_re]; exact Real.log_lt_log (lt_trans (by linarith only [hd₃r₀]) hsec.1) (lt_of_lt_of_le hsec.2.1 hrGout),
      by rw [cm1_sectorLog_im]; linarith only [hθ_lo_i, harg.1],
      by rw [cm1_sectorLog_im]; linarith only [hθ_hi_i, harg.2]⟩
  · set φ_i : ℝ := ((2 * (i - 1) + 1 : ℕ) : ℝ) * (Real.pi / 6)
    have hUi : cm1P7U c₃ ζ d₃ r₀ i = cm1PolarSector (5 * d₃ * r₀) ((46 / 100 : ℝ) * ζ) φ_i (Real.pi / 3) := by
      simp only [cm1P7U, hend, ↓reduceIte, φ_i]
    have hexp_i : Complex.exp ((cm1P7ThetaSec θ_top i : ℂ) * I) = Complex.exp ((φ_i : ℂ) * I) := by
      rw [cm1_p7_thetaSec_exp hθtop_exp hi]; simp only [hend, ↓reduceIte, φ_i]
    have hrot_i : ∀ w : ℂ, w * Complex.exp (-((cm1P7ThetaSec θ_top i : ℂ) * I)) =
        w * Complex.exp (-((φ_i : ℂ) * I)) := fun w => by
      rw [Complex.exp_neg, hexp_i, Complex.exp_neg]
    refine ⟨hUi ▸ cm1_polarSector_isOpen _ _ _ _, fun w hw => ?_,
      fun w hw => by rw [hUi] at hw; rw [hrot_i]; exact hw.2.2.1,
      fun w hw => ?_⟩
    · rw [hUi] at hw
      have hwre : w.re < ζ - c₃ * ζ / 96 := by
        have h1 : w.re ≤ ‖w‖ := Complex.re_le_norm w
        nlinarith only [h1, hw.2.1, hc₃le, hζ]
      have hwnorm : ‖w - (ζ : ℂ)‖ < (146 / 100 : ℝ) * ζ := by
        have htri := norm_sub_le w (ζ : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hζ.le] at htri
        linarith only [htri, hw.2.1, hζ]
      exact ⟨hwre, hwnorm⟩
    · rw [hUi] at hw
      have harg_lt : |Complex.arg (w * Complex.exp (-((cm1P7ThetaSec θ_top i : ℂ) * I)))| < Real.pi / 3 := by
        rw [hrot_i]; exact hw.2.2.2
      have harg := abs_lt.mp harg_lt
      have hnorm_lt_out : ‖w‖ < r_G_out := lt_of_lt_of_le (lt_trans hw.2.1 (by linarith only [hζ])) hrGout
      exact ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log hrGin (lt_of_le_of_lt hrGin_le hw.1),
        by rw [cm1_sectorLog_re]; exact Real.log_lt_log (lt_trans (by linarith only [hd₃r₀]) hw.1) hnorm_lt_out,
        by rw [cm1_sectorLog_im]; linarith only [hθ_lo_i, harg.1],
        by rw [cm1_sectorLog_im]; linarith only [hθ_hi_i, harg.2]⟩

theorem cm1_p7_S_domain_and_variation
    {c₃ ζ r_S_in r_S_out α_S τ_S θ_S : ℝ} {m_S : ℕ} {u_S : ℂ → ℝ}
    (hc₃pos : 0 < c₃) (hc₃le : c₃ ≤ 1) (hζ : 0 < ζ)
    (hrSin : 0 < r_S_in) (hrSin_le : r_S_in ≤ c₃ * ζ / 96) (hrSout : (146 / 100 : ℝ) * ζ ≤ r_S_out)
    (hτS0 : 0 ≤ τ_S)
    (hS_sm : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S, ContDiffAt ℝ ∞ u_S w)
    (hS_gr : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S,
      fderiv ℝ u_S w 1 ^ 2 + fderiv ℝ u_S w I ^ 2 ≤ τ_S ^ 2 * Real.exp (2 * w.re))
    (hθS_exp : Complex.exp ((θ_S : ℂ) * I) = -1)
    (hθS_lo : α_S + Real.pi / 2 ≤ θ_S)
    (hθS_hi : θ_S + Real.pi / 2 ≤ α_S + 2 * Real.pi * (m_S : ℝ)) :
    let S : ℂ → ℝ := fun w => u_S (cm1SectorLog θ_S (w - (ζ : ℂ)))
    let p_re : ℝ := ζ - c₃ * ζ / 24
    (∀ w ∈ cm1P7WS c₃ ζ, 0 < ((w - (ζ : ℂ)) * Complex.exp (-((θ_S : ℂ) * I))).re) ∧
    (∀ w ∈ cm1P7WS c₃ ζ, cm1SectorLog θ_S (w - (ζ : ℂ)) ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S) ∧
    (∀ w ∈ cm1P7WS c₃ ζ, ContDiffAt ℝ ∞ S w) ∧
    (∀ x ρ, closedBall x ρ ⊆ cm1P7WS c₃ ζ → ∀ z ∈ closedBall x ρ, |S z - S x| ≤ τ_S * ‖z - x‖) ∧
    (∀ x ∈ cm1P7VRad c₃ ζ, |S x - S (p_re : ℂ)| ≤ τ_S * (p_re - x.re)) ∧
    (∀ t : ℝ, |S ((((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) - S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)| ≤
      τ_S * ((4 / 10 : ℝ) * ζ * min |t| |2 * Real.pi - t|)) := by
  intro S p_re
  have hp_re_pos : (23 / 24 : ℝ) * ζ ≤ p_re := by dsimp [p_re]; nlinarith only [hc₃le, hζ]
  have hp_re_lt : p_re < ζ := by dsimp [p_re]; nlinarith only [hc₃pos, hζ]
  have h410_lt_p : (4 / 10 : ℝ) * ζ < p_re := by linarith only [hp_re_pos, hζ]
  have hS_rot : ∀ w : ℂ, (w - (ζ : ℂ)) * Complex.exp (-((θ_S : ℂ) * I)) = (ζ : ℂ) - w := fun w => by
    rw [Complex.exp_neg, hθS_exp, inv_neg, inv_one]; ring
  have hS_re_pos : ∀ w ∈ cm1P7WS c₃ ζ, 0 < ((w - (ζ : ℂ)) * Complex.exp (-((θ_S : ℂ) * I))).re := fun w hw => by
    rw [hS_rot]; simp only [sub_re, ofReal_re]; nlinarith only [hw.1, hc₃pos, hζ]
  have hS_mem : ∀ w ∈ cm1P7WS c₃ ζ, cm1SectorLog θ_S (w - (ζ : ℂ)) ∈ almostFlatLogRegion r_S_in r_S_out α_S m_S := by
    intro w hw
    have hre_big : c₃ * ζ / 96 < ((ζ : ℂ) - w).re := by
      simp only [sub_re, ofReal_re]; linarith only [hw.1]
    have hnorm_gt : c₃ * ζ / 96 < ‖w - (ζ : ℂ)‖ := by
      have h1 : ((ζ : ℂ) - w).re ≤ ‖(ζ : ℂ) - w‖ := Complex.re_le_norm _
      rw [norm_sub_rev] at h1; linarith only [hre_big, h1]
    have harg := abs_lt.mp (cm1_p7_abs_arg_lt_pi_div_two (hS_re_pos w hw))
    exact ⟨by rw [cm1_sectorLog_re]; exact Real.log_lt_log hrSin (lt_of_le_of_lt hrSin_le hnorm_gt),
      by rw [cm1_sectorLog_re]; exact Real.log_lt_log (lt_trans (by positivity) hnorm_gt) (lt_of_lt_of_le hw.2 hrSout),
      by rw [cm1_sectorLog_im]; linarith only [hθS_lo, harg.1],
      by rw [cm1_sectorLog_im]; linarith only [hθS_hi, harg.2]⟩
  obtain ⟨hS_smooth, hS_dir, hS_lip⟩ :=
    cm1_p7_sectorLog_lip_and_smooth hrSin hτS0 hS_sm hS_gr hS_re_pos hS_mem
  have hS_seg_lip : ∀ x ∈ cm1P7VRad c₃ ζ, |S x - S (p_re : ℂ)| ≤ τ_S * (p_re - x.re) := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    set r_x : ℝ := a * ((4 / 10 : ℝ) * ζ) + b * p_re
    have hrx_lo : (4 / 10 : ℝ) * ζ ≤ r_x := by
      have h1 : b * ((4 / 10 : ℝ) * ζ) ≤ b * p_re := mul_le_mul_of_nonneg_left h410_lt_p.le hb
      have h2 : (a + b) * ((4 / 10 : ℝ) * ζ) = (4 / 10 : ℝ) * ζ := by rw [hab, one_mul]
      dsimp only [r_x]; linarith only [h1, h2]
    have hrx_hi : r_x ≤ p_re := by
      have h1 : a * ((4 / 10 : ℝ) * ζ) ≤ a * p_re := mul_le_mul_of_nonneg_left h410_lt_p.le ha
      have h2 : (a + b) * p_re = p_re := by rw [hab, one_mul]
      dsimp only [r_x]; linarith only [h1, h2]
    have hx_eq : a • (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) + b • (p_re : ℂ) = (r_x : ℂ) := by
      apply Complex.ext <;> simp [r_x, Complex.real_smul]
    rw [hx_eq, ofReal_re]
    have hseg_sub : segment ℝ ((r_x : ℂ)) (p_re : ℂ) ⊆ cm1P7WS c₃ ζ := by
      rintro w ⟨c₁, c₂, hc₁, hc₂, hc12, rfl⟩
      have hw_re : (c₁ • (r_x : ℂ) + c₂ • (p_re : ℂ)).re = c₁ * r_x + c₂ * p_re := by simp [Complex.real_smul]
      have hw_im : (c₁ • (r_x : ℂ) + c₂ • (p_re : ℂ)).im = 0 := by simp [Complex.real_smul]
      have hw_lo : (4 / 10 : ℝ) * ζ ≤ c₁ * r_x + c₂ * p_re := by
        have h1 : c₁ * ((4 / 10 : ℝ) * ζ) ≤ c₁ * r_x := mul_le_mul_of_nonneg_left hrx_lo hc₁
        have h2 : c₂ * ((4 / 10 : ℝ) * ζ) ≤ c₂ * p_re := mul_le_mul_of_nonneg_left h410_lt_p.le hc₂
        have h3 : (c₁ + c₂) * ((4 / 10 : ℝ) * ζ) = (4 / 10 : ℝ) * ζ := by rw [hc12, one_mul]
        linarith only [h1, h2, h3]
      have hw_hi : c₁ * r_x + c₂ * p_re ≤ p_re := by
        have h1 : c₁ * r_x ≤ c₁ * p_re := mul_le_mul_of_nonneg_left hrx_hi hc₁
        have h2 : (c₁ + c₂) * p_re = p_re := by rw [hc12, one_mul]
        linarith only [h1, h2]
      have hlt : p_re < ζ - c₃ * ζ / 96 := by dsimp only [p_re]; nlinarith only [hc₃pos, hζ]
      refine ⟨by rw [hw_re]; linarith only [hw_hi, hlt], ?_⟩
      have hw_eq : c₁ • (r_x : ℂ) + c₂ • (p_re : ℂ) - (ζ : ℂ) = ((c₁ * r_x + c₂ * p_re - ζ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [Complex.real_smul]
      rw [hw_eq, Complex.norm_real, Real.norm_of_nonpos (by linarith only [hw_hi, hp_re_lt])]
      linarith only [hw_lo, hζ]
    have hmv := (convex_segment (r_x : ℂ) (p_re : ℂ)).norm_image_sub_le_of_norm_fderiv_le (f := S)
      (fun y hy => (hS_smooth y (hseg_sub hy)).differentiableAt (by simp))
      (fun y hy => ContinuousLinearMap.opNorm_le_bound _ hτS0 fun d => by
        simpa only [Real.norm_eq_abs] using hS_dir y (hseg_sub hy) d)
      (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    rw [Real.norm_eq_abs, show (r_x : ℂ) - (p_re : ℂ) = ((r_x - p_re : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hrx_hi), neg_sub] at hmv
    exact hmv
  have hS_circle_lip : ∀ t : ℝ,
      |S ((((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) - S (((4 / 10 : ℝ) * ζ : ℝ) : ℂ)| ≤
        τ_S * ((4 / 10 : ℝ) * ζ * min |t| |2 * Real.pi - t|) := by
    intro t
    have hball_sub : closedBall (0 : ℂ) ((4 / 10 : ℝ) * ζ) ⊆ cm1P7WS c₃ ζ := by
      intro w hw
      rw [mem_closedBall, dist_zero_right] at hw
      have hre : w.re < ζ - c₃ * ζ / 96 := by
        have h1 := Complex.re_le_norm w; nlinarith only [h1, hw, hc₃le, hζ]
      have hdist : ‖w - (ζ : ℂ)‖ < (146 / 100 : ℝ) * ζ := by
        have htri := norm_sub_le w (ζ : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hζ.le] at htri
        linarith only [htri, hw, hζ]
      exact ⟨hre, hdist⟩
    have hm1 : (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I) ∈ closedBall (0 : ℂ) ((4 / 10 : ℝ) * ζ) := by
      rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hm0 : (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) ∈ closedBall (0 : ℂ) ((4 / 10 : ℝ) * ζ) := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hmv := (convex_closedBall (0 : ℂ) ((4 / 10 : ℝ) * ζ)).norm_image_sub_le_of_norm_fderiv_le (f := S)
      (fun y hy => (hS_smooth y (hball_sub hy)).differentiableAt (by simp))
      (fun y hy => ContinuousLinearMap.opNorm_le_bound _ hτS0 fun d => by
        simpa only [Real.norm_eq_abs] using hS_dir y (hball_sub hy) d) hm0 hm1
    rw [Real.norm_eq_abs] at hmv
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hτS0)
    have hdiff : (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I) - (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) =
        (((4 / 10 : ℝ) * ζ : ℝ) : ℂ) * (Complex.exp ((t : ℂ) * I) - 1) := by ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_min_iff]
    constructor
    · simpa [Complex.exp_zero] using cm1_p7_exp_sub_norm_le t 0
    · have heq : (1 : ℂ) = Complex.exp (((2 * Real.pi : ℝ) : ℂ) * I) := by
        push_cast; exact Complex.exp_two_pi_mul_I.symm
      rw [heq, abs_sub_comm]; exact cm1_p7_exp_sub_norm_le t (2 * Real.pi)
  exact ⟨hS_re_pos, hS_mem, hS_smooth, hS_lip, hS_seg_lip, hS_circle_lip⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_p7_sector_props
#print axioms TwoAxisHelicoid.cm1_p7_S_domain_and_variation
