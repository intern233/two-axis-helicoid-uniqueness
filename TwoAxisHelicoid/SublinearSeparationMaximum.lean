import TwoAxisHelicoid.SublinearSeparationLogEnergy
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.SecondDerivative.Minimum

/-!
# The weak maximum principle for `div (M ∇w) = 0` on planar disks

`sublinearSepDivergence M φ` is the classical divergence
`∂ₓ (M₀₀ ∂ₓφ + M₀₁ ∂ᵧφ) + ∂ᵧ (M₁₀ ∂ₓφ + M₁₁ ∂ᵧφ)` of the flux `M ∇φ`.

At an interior maximum of a `C²` function the gradient vanishes, so the
divergence is the pairing `Σ Mᵢⱼ ∂ᵢ∂ⱼφ` of the coefficient with the Hessian
(`sublinear_sep_divergence_critical`); since the Hessian is negative
semidefinite and the symmetric part of `M` is positive definite, it is `≤ 0`
(`sublinear_sep_trace_nonpos`, `sublinear_sep_divergence_nonpos`). The barrier
`e^{γ Re z}` has divergence `γ e^{γ Re z} (γ M₀₀ + ∂ₓM₀₀ + ∂ᵧM₁₀) > 0` for `γ`
large (`sublinear_sep_barrier_divergence`). The usual perturbation argument then
gives the weak maximum principle on closed disks for classical solutions with
`C¹` coefficients (`sublinear_sep_maximum_principle`,
`sublinear_sep_minimum_principle`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology
open scoped ContDiff Topology Matrix

/-- The classical divergence `div (M ∇φ)`. -/
def sublinearSepDivergence (M : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun y => M y 0 0 * fderiv ℝ φ y 1 + M y 0 1 * fderiv ℝ φ y Complex.I) z 1 +
    fderiv ℝ (fun y => M y 1 0 * fderiv ℝ φ y 1 + M y 1 1 * fderiv ℝ φ y Complex.I) z Complex.I

theorem sublinear_sep_slope_differentiableAt {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z)
    (e : ℂ) : DifferentiableAt ℝ (fun y => fderiv ℝ φ y e) z :=
  ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const e)

theorem sublinear_sep_slope_fderiv {φ : ℂ → ℝ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) (e d : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ φ y e) z d = fderiv ℝ (fderiv ℝ φ) z d e := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hD (differentiableAt_const e)]
  simp

/-- At a critical point the divergence is the coefficient paired with the
Hessian. -/
theorem sublinear_sep_divergence_critical {M : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {φ : ℂ → ℝ}
    {z : ℂ} (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) z) (hφ : ContDiffAt ℝ 2 φ z)
    (critical : fderiv ℝ φ z = 0) :
    sublinearSepDivergence M φ z =
      M z 0 0 * fderiv ℝ (fderiv ℝ φ) z 1 1 + M z 0 1 * fderiv ℝ (fderiv ℝ φ) z 1 Complex.I +
        (M z 1 0 * fderiv ℝ (fderiv ℝ φ) z Complex.I 1 +
          M z 1 1 * fderiv ℝ (fderiv ℝ φ) z Complex.I Complex.I) := by
  have d1 := sublinear_sep_slope_differentiableAt hφ 1
  have dI := sublinear_sep_slope_differentiableAt hφ Complex.I
  unfold sublinearSepDivergence
  rw [fderiv_fun_add ((hM 0 0).fun_mul d1) ((hM 0 1).fun_mul dI),
    fderiv_fun_add ((hM 1 0).fun_mul d1) ((hM 1 1).fun_mul dI),
    fderiv_fun_mul (hM 0 0) d1, fderiv_fun_mul (hM 0 1) dI,
    fderiv_fun_mul (hM 1 0) d1, fderiv_fun_mul (hM 1 1) dI]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, sublinear_sep_slope_fderiv hφ,
    critical, _root_.zero_apply, zero_mul, add_zero]

/-- The Hessian is negative semidefinite at a local maximum. -/
theorem sublinear_sep_second_nonpos_of_localMax {φ : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (hmax : IsLocalMax φ z) (v : ℂ) :
    fderiv ℝ (fderiv ℝ φ) z v v ≤ 0 := by
  have h := DifferentialGeometry.Analysis.secondDirectional_nonneg_of_localMin hφ.neg hmax.neg v
  have e1 : (fun q => fderiv ℝ (fun x => -φ x) q v) = fun q => -(fderiv ℝ φ q v) := by
    funext q
    rw [fderiv_fun_neg]
    rfl
  rw [e1, fderiv_fun_neg, _root_.neg_apply, sublinear_sep_slope_fderiv hφ] at h
  linarith

/-- `Σ Mᵢⱼ Hᵢⱼ ≤ 0` for a coefficient with positive definite symmetric part and
a negative semidefinite symmetric Hessian. -/
theorem sublinear_sep_trace_nonpos {m00 m01 m10 m11 a b c lam : ℝ} (hlam : 0 < lam)
    (coercive : ∀ x y : ℝ,
      lam * (x ^ 2 + y ^ 2) ≤ (m00 * x + m01 * y) * x + (m10 * x + m11 * y) * y)
    (nsd : ∀ x y : ℝ, x ^ 2 * a + 2 * x * y * b + y ^ 2 * c ≤ 0) :
    m00 * a + m01 * b + (m10 * b + m11 * c) ≤ 0 := by
  have h00 : lam ≤ m00 := by
    have := coercive 1 0
    norm_num at this
    linarith
  have hm00 : 0 < m00 := by linarith
  have hdet : ((m01 + m10) / 2) ^ 2 ≤ m00 * m11 := by
    have h := coercive (-((m01 + m10) / 2)) m00
    have e : (m00 * -((m01 + m10) / 2) + m01 * m00) * -((m01 + m10) / 2) +
        (m10 * -((m01 + m10) / 2) + m11 * m00) * m00 =
          m00 * (m00 * m11 - ((m01 + m10) / 2) ^ 2) := by ring
    rw [e] at h
    have hpos : 0 ≤ lam * ((-((m01 + m10) / 2)) ^ 2 + m00 ^ 2) := by positivity
    have := le_trans hpos h
    nlinarith
  have q1 := nsd 1 (((m01 + m10) / 2) / m00)
  have q2 := nsd 0 1
  norm_num at q2
  have key : m00 * a + m01 * b + (m10 * b + m11 * c) =
      m00 * (1 ^ 2 * a + 2 * 1 * (((m01 + m10) / 2) / m00) * b +
          (((m01 + m10) / 2) / m00) ^ 2 * c) +
        (m11 - ((m01 + m10) / 2) ^ 2 / m00) * c := by
    field_simp
    ring
  rw [key]
  have t1 : m00 * (1 ^ 2 * a + 2 * 1 * (((m01 + m10) / 2) / m00) * b +
      (((m01 + m10) / 2) / m00) ^ 2 * c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm00.le q1
  have hm : 0 ≤ m11 - ((m01 + m10) / 2) ^ 2 / m00 := by
    rw [sub_nonneg, div_le_iff₀ hm00]
    linarith
  have t2 : (m11 - ((m01 + m10) / 2) ^ 2 / m00) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm q2
  linarith

/-- **The divergence is nonpositive at a local maximum.** -/
theorem sublinear_sep_divergence_nonpos {M : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {φ : ℂ → ℝ} {z : ℂ}
    {lam : ℝ} (hlam : 0 < lam) (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) z)
    (hφ : ContDiffAt ℝ 2 φ z) (hmax : IsLocalMax φ z)
    (coercive : ∀ ξ : Fin 2 → ℝ, lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (M z *ᵥ ξ) ⬝ᵥ ξ) :
    sublinearSepDivergence M φ z ≤ 0 := by
  rw [sublinear_sep_divergence_critical hM hφ hmax.fderiv_eq_zero]
  have hsym : fderiv ℝ (fderiv ℝ φ) z Complex.I 1 = fderiv ℝ (fderiv ℝ φ) z 1 Complex.I :=
    (hφ.isSymmSndFDerivAt (by simp)).eq Complex.I 1
  rw [hsym]
  apply sublinear_sep_trace_nonpos hlam
  · intro x y
    have h := coercive ![x, y]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  · intro x y
    have h := sublinear_sep_second_nonpos_of_localMax hφ hmax (x • (1 : ℂ) + y • Complex.I)
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h
    rw [hsym] at h
    nlinarith [h]

/-- The barrier `e^{γ Re z}`. -/
theorem sublinear_sep_barrier_hasFDerivAt (γ : ℝ) (y : ℂ) :
    HasFDerivAt (fun y : ℂ => γ * Real.exp (γ * y.re))
      (γ • (Real.exp (γ * y.re) • (γ • Complex.reCLM))) y := by
  have h1 : HasFDerivAt (fun y : ℂ => γ * y.re) (γ • Complex.reCLM) y :=
    Complex.reCLM.hasFDerivAt.const_mul γ
  have h2 : HasFDerivAt (fun y : ℂ => Real.exp (γ * y.re))
      (Real.exp (γ * y.re) • (γ • Complex.reCLM)) y :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt y h1
  exact h2.const_mul γ

theorem sublinear_sep_barrier_slopes (γ : ℝ) (y : ℂ) :
    fderiv ℝ (fun y : ℂ => Real.exp (γ * y.re)) y 1 = γ * Real.exp (γ * y.re) ∧
      fderiv ℝ (fun y : ℂ => Real.exp (γ * y.re)) y Complex.I = 0 := by
  have h1 : HasFDerivAt (fun y : ℂ => γ * y.re) (γ • Complex.reCLM) y :=
    Complex.reCLM.hasFDerivAt.const_mul γ
  have h2 : HasFDerivAt (fun y : ℂ => Real.exp (γ * y.re))
      (Real.exp (γ * y.re) • (γ • Complex.reCLM)) y :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt y h1
  rw [h2.fderiv]
  simp only [_root_.smul_apply, Complex.reCLM_apply, Complex.one_re, Complex.I_re, smul_eq_mul]
  constructor <;> ring

/-- The divergence of the barrier. -/
theorem sublinear_sep_barrier_divergence {M : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {z : ℂ} (γ : ℝ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) z) :
    sublinearSepDivergence M (fun y => Real.exp (γ * y.re)) z =
      γ * Real.exp (γ * z.re) * (γ * M z 0 0 + fderiv ℝ (fun y => M y 0 0) z 1 +
        fderiv ℝ (fun y => M y 1 0) z Complex.I) := by
  unfold sublinearSepDivergence
  simp only [(sublinear_sep_barrier_slopes γ _).1, (sublinear_sep_barrier_slopes γ _).2,
    mul_zero, add_zero]
  have hg := sublinear_sep_barrier_hasFDerivAt γ z
  rw [fderiv_fun_mul (hM 0 0) hg.differentiableAt, fderiv_fun_mul (hM 1 0) hg.differentiableAt,
    hg.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.one_re,
    Complex.I_re, smul_eq_mul]
  ring

/-- Linearity of the divergence under adding a multiple of a smooth function. -/
theorem sublinear_sep_divergence_add {M : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {w ψ : ℂ → ℝ}
    {U : Set ℂ} {z : ℂ} (openU : IsOpen U) (hz : z ∈ U) (ε : ℝ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) z)
    (hw : ∀ y ∈ U, ContDiffAt ℝ 2 w y) (hψ : ContDiff ℝ 2 ψ) :
    sublinearSepDivergence M (fun y => w y + ε * ψ y) z =
      sublinearSepDivergence M w z + ε * sublinearSepDivergence M ψ z := by
  have slope : ∀ y ∈ U, ∀ e : ℂ,
      fderiv ℝ (fun y => w y + ε * ψ y) y e = fderiv ℝ w y e + ε * fderiv ℝ ψ y e := by
    intro y hy e
    have hd := ((hw y hy).differentiableAt two_ne_zero).hasFDerivAt.fun_add
      ((hψ.differentiable two_ne_zero y).hasFDerivAt.const_mul ε)
    rw [hd.fderiv]
    simp
  have germ (i : Fin 2) : (fun y => M y i 0 * fderiv ℝ (fun y => w y + ε * ψ y) y 1 +
        M y i 1 * fderiv ℝ (fun y => w y + ε * ψ y) y Complex.I) =ᶠ[𝓝 z]
      fun y => (M y i 0 * fderiv ℝ w y 1 + M y i 1 * fderiv ℝ w y Complex.I) +
        ε * (M y i 0 * fderiv ℝ ψ y 1 + M y i 1 * fderiv ℝ ψ y Complex.I) := by
    filter_upwards [openU.mem_nhds hz] with y hy
    rw [slope y hy 1, slope y hy Complex.I]
    ring
  have hw2 := hw z hz
  have hψ2 : ContDiffAt ℝ 2 ψ z := hψ.contDiffAt
  have dW (i : Fin 2) : DifferentiableAt ℝ
      (fun y => M y i 0 * fderiv ℝ w y 1 + M y i 1 * fderiv ℝ w y Complex.I) z :=
    ((hM i 0).fun_mul (sublinear_sep_slope_differentiableAt hw2 1)).fun_add
      ((hM i 1).fun_mul (sublinear_sep_slope_differentiableAt hw2 Complex.I))
  have dP (i : Fin 2) : DifferentiableAt ℝ
      (fun y => M y i 0 * fderiv ℝ ψ y 1 + M y i 1 * fderiv ℝ ψ y Complex.I) z :=
    ((hM i 0).fun_mul (sublinear_sep_slope_differentiableAt hψ2 1)).fun_add
      ((hM i 1).fun_mul (sublinear_sep_slope_differentiableAt hψ2 Complex.I))
  unfold sublinearSepDivergence
  simp only [(germ 0).fderiv_eq, (germ 1).fderiv_eq, fderiv_fun_add (dW 0) ((dP 0).const_mul ε),
    fderiv_fun_add (dW 1) ((dP 1).const_mul ε), fderiv_const_mul (dP 0) ε,
    fderiv_const_mul (dP 1) ε, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- **The weak maximum principle on closed disks.** A classical solution of
`div (M ∇w) = 0` near a closed disk, with `C¹` coefficients whose symmetric part
is uniformly positive definite, is bounded on the disk by its bound on the
boundary circle. -/
theorem sublinear_sep_maximum_principle {M : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {w : ℂ → ℝ}
    {U : Set ℂ} {c : ℂ} {t lam m : ℝ} (openU : IsOpen U) (inside : closedBall c t ⊆ U)
    (hlam : 0 < lam) (smoothM : ∀ i j, ∀ z ∈ U, ContDiffAt ℝ 1 (fun y => M y i j) z)
    (coercive : ∀ z ∈ U, ∀ ξ : Fin 2 → ℝ, lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (M z *ᵥ ξ) ⬝ᵥ ξ)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ 2 w z)
    (equation : ∀ z ∈ U, sublinearSepDivergence M w z = 0)
    (boundary : ∀ z ∈ sphere c t, w z ≤ m) :
    ∀ z ∈ closedBall c t, w z ≤ m := by
  intro z₀ hz₀
  have hM : ∀ y ∈ U, ∀ i j, DifferentiableAt ℝ (fun y => M y i j) y :=
    fun y hy i j => (smoothM i j y hy).differentiableAt one_ne_zero
  have contD : ContinuousOn (fun y => |fderiv ℝ (fun y => M y 0 0) y 1| +
      |fderiv ℝ (fun y => M y 1 0) y Complex.I|) (closedBall c t) := by
    intro y hy
    have a0 := ((smoothM 0 0 y (inside hy)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have a1 := ((smoothM 1 0 y (inside hy)).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact ((a0.clm_apply continuousAt_const).abs.add
      (a1.clm_apply continuousAt_const).abs).continuousWithinAt
  obtain ⟨D, hD⟩ := (isCompact_closedBall c t).exists_bound_of_continuousOn contD
  set γ : ℝ := (|D| + 1) / lam with hγdef
  have hγ : 0 < γ := by positivity
  have hγlam : γ * lam = |D| + 1 := by rw [hγdef]; field_simp
  set ψ : ℂ → ℝ := fun y => Real.exp (γ * y.re) with hψdef
  have hψ : ContDiff ℝ 2 ψ := Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)
  have barrier : ∀ y ∈ closedBall c t, 0 < sublinearSepDivergence M ψ y := by
    intro y hy
    rw [sublinear_sep_barrier_divergence γ (hM y (inside hy))]
    have h00 : lam ≤ M y 0 0 := by
      have := coercive y (inside hy) ![1, 0]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hb := hD y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
    have s1 := neg_abs_le (fderiv ℝ (fun y => M y 0 0) y 1)
    have s2 := neg_abs_le (fderiv ℝ (fun y => M y 1 0) y Complex.I)
    have hDa := le_abs_self D
    have : 0 < γ * M y 0 0 + fderiv ℝ (fun y => M y 0 0) y 1 +
        fderiv ℝ (fun y => M y 1 0) y Complex.I := by
      have := mul_le_mul_of_nonneg_left h00 hγ.le
      linarith
    positivity
  by_contra hbad
  push Not at hbad
  set Ψ : ℝ := Real.exp (γ * (c.re + t)) with hΨdef
  have hΨ : 0 < Ψ := Real.exp_pos _
  have ψle : ∀ y ∈ closedBall c t, ψ y ≤ Ψ := by
    intro y hy
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hγ.le
    have h1 := Complex.abs_re_le_norm (y - c)
    have h2 : ‖y - c‖ ≤ t := by rw [← dist_eq_norm]; exact hy
    rw [Complex.sub_re] at h1
    linarith [le_abs_self (y.re - c.re)]
  set ε : ℝ := (w z₀ - m) / (2 * Ψ) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hεΨ : ε * Ψ = (w z₀ - m) / 2 := by rw [hεdef]; field_simp
  set φ : ℂ → ℝ := fun y => w y + ε * ψ y with hφdef
  have φcont : ContinuousOn φ (closedBall c t) := fun y hy =>
    ((smooth y (inside hy)).continuousAt.add
      (continuousAt_const.mul hψ.continuous.continuousAt)).continuousWithinAt
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall c t).exists_isMaxOn ⟨z₀, hz₀⟩ φcont
  by_cases hpin : p ∈ ball c t
  · have hloc : IsLocalMax φ p :=
      hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hpin) ball_subset_closedBall)
    have hφ2 : ContDiffAt ℝ 2 φ p :=
      (smooth p (inside hp)).add (contDiffAt_const.mul hψ.contDiffAt)
    have neg := sublinear_sep_divergence_nonpos hlam (hM p (inside hp)) hφ2 hloc
      (coercive p (inside hp))
    have pos : 0 < sublinearSepDivergence M φ p := by
      rw [hφdef, sublinear_sep_divergence_add openU (inside hp) ε (hM p (inside hp)) smooth hψ,
        equation p (inside hp), zero_add]
      exact mul_pos hε (barrier p hp)
    linarith
  · have hsph : p ∈ sphere c t := by
      rw [mem_sphere]
      rw [mem_closedBall] at hp
      rw [mem_ball] at hpin
      linarith
    have h1 : φ z₀ ≤ φ p := hmax hz₀
    have h2 : w p ≤ m := boundary p hsph
    have h3 : ψ p ≤ Ψ := ψle p hp
    have h4 : 0 < ψ z₀ := Real.exp_pos _
    have h5 : ε * ψ p ≤ ε * Ψ := mul_le_mul_of_nonneg_left h3 hε.le
    simp only [hφdef] at h1
    nlinarith

/-- The divergence is odd. -/
theorem sublinear_sep_divergence_neg (M : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (w : ℂ → ℝ) (z : ℂ) :
    sublinearSepDivergence M (fun y => -w y) z = -sublinearSepDivergence M w z := by
  unfold sublinearSepDivergence
  have e (i : Fin 2) : (fun y => M y i 0 * fderiv ℝ (fun y => -w y) y 1 +
      M y i 1 * fderiv ℝ (fun y => -w y) y Complex.I) =
        fun y => -(M y i 0 * fderiv ℝ w y 1 + M y i 1 * fderiv ℝ w y Complex.I) := by
    funext y
    simp only [fderiv_fun_neg, _root_.neg_apply]
    ring
  rw [e 0, e 1, fderiv_fun_neg, fderiv_fun_neg]
  simp only [_root_.neg_apply]
  ring

/-- **The weak minimum principle on closed disks.** -/
theorem sublinear_sep_minimum_principle {M : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {w : ℂ → ℝ}
    {U : Set ℂ} {c : ℂ} {t lam m : ℝ} (openU : IsOpen U) (inside : closedBall c t ⊆ U)
    (hlam : 0 < lam) (smoothM : ∀ i j, ∀ z ∈ U, ContDiffAt ℝ 1 (fun y => M y i j) z)
    (coercive : ∀ z ∈ U, ∀ ξ : Fin 2 → ℝ, lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (M z *ᵥ ξ) ⬝ᵥ ξ)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ 2 w z)
    (equation : ∀ z ∈ U, sublinearSepDivergence M w z = 0)
    (boundary : ∀ z ∈ sphere c t, m ≤ w z) :
    ∀ z ∈ closedBall c t, m ≤ w z := by
  have key := sublinear_sep_maximum_principle (w := fun y => -w y) (m := -m) openU inside hlam
    smoothM coercive (fun z hz => (smooth z hz).neg)
    (fun z hz => by rw [sublinear_sep_divergence_neg, equation z hz, neg_zero])
    (fun z hz => neg_le_neg (boundary z hz))
  intro z hz
  have := key z hz
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_divergence_critical
#print axioms TwoAxisHelicoid.sublinear_sep_divergence_nonpos
#print axioms TwoAxisHelicoid.sublinear_sep_barrier_divergence
#print axioms TwoAxisHelicoid.sublinear_sep_maximum_principle
#print axioms TwoAxisHelicoid.sublinear_sep_minimum_principle
