import TwoAxisHelicoid.UTSMinimalGraphGauss
import TwoAxisHelicoid.SublinearSepSheetGradientWindow

/-!
# Log-polar slope, its derivative, the minimal-surface source and the log Heinz bound
(UTS, Lemma S and Corollary P_log)

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §2.0, §3.1, §3.2.

In log-polar coordinates `ζ = t + iθ` the graph is `logarithmicGraph u`. Its Cartesian slope
is `v(ζ) = e^{-ζ̄}(∂_t u + i ∂_θ u)` (`utsMgSlope`), and the scale-invariant Hessian is
`H(ζ) = ‖D v(ζ)‖` (`utsMgHess`), the norm of the log-coordinate derivative of the slope
field; it equals `ρ ‖∇² ũ(e^ζ)‖` for the Cartesian branch `ũ = u ∘ logarithmicGraphBranch ζ`.

* `uts_mg_branch_slope`: the Cartesian slope of the branch is `v ∘ branch`.
* `uts_mg_branch_slope_fderiv`: `D(∇ũ)(0) k = D v(ζ) (k e^{-ζ})`.
* `uts_mg_source_bound` (Lemma S2): `‖D v(ζ) 1 - i D v(ζ) i‖ ≤ ‖v(ζ)‖² H(ζ)`, from the
  symmetry of the Hessian and the minimal graph equation of the branch.
* `uts_mg_hess_le_osc` (Corollary P_log): if `‖v‖ ≤ 1/3` and `‖v - c‖ ≤ η` on the unit disk
  around `ζ`, then `H(ζ) ≤ 21504 η`. The constant is `3 · 1792 · 4`: Lemma P on the
  Cartesian disk of radius `ρ/2` with oscillation `2η`, and the polarization bound `3` for
  the operator norm of a symmetric form.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped ContDiff Topology

/-- The Cartesian slope of a log-parametrized graph, `v(ζ) = e^{-ζ̄} (∂_t u + i ∂_θ u)`. -/
def utsMgSlope (u : ℂ → ℝ) (ζ : ℂ) : ℂ := (starRingEnd ℂ) (exp (-ζ)) * utsMgGrad u ζ

/-- The scale-invariant Hessian `H(ζ) = ‖D v(ζ)‖`. -/
def utsMgHess (u : ℂ → ℝ) (ζ : ℂ) : ℝ := ‖fderiv ℝ (utsMgSlope u) ζ‖

theorem uts_mg_grad_eq (f : ℂ → ℝ) (z : ℂ) :
    utsMgGrad f z = ((fderiv ℝ f z 1 : ℝ) : ℂ) + (fderiv ℝ f z I) • I := by
  apply Complex.ext <;> simp [utsMgGrad]

/-- The derivative of the Cartesian slope has real part `∂_k f_x` and imaginary part
`∂_k f_y`. -/
theorem uts_mg_grad_hasFDerivAt {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (utsMgGrad f)
      (ofRealCLM.comp (fderiv ℝ (graphSlope f 1) z) +
        (fderiv ℝ (graphSlope f I) z).smulRight I) z := by
  have hp := ((graphSlope_smooth hf 1).differentiableAt one_ne_zero).hasFDerivAt
  have hq := ((graphSlope_smooth hf I).differentiableAt one_ne_zero).hasFDerivAt
  have h := (ofRealCLM.hasFDerivAt.comp z hp).add (hq.smul_const I)
  have e : utsMgGrad f = fun x => ofRealCLM (graphSlope f 1 x) + graphSlope f I x • I := by
    funext x
    rw [uts_mg_grad_eq]
    rfl
  rw [e]
  exact h

theorem uts_mg_grad_fderiv_re_im {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (k : ℂ) :
    (fderiv ℝ (utsMgGrad f) z k).re = fderiv ℝ (fderiv ℝ f) z k 1 ∧
      (fderiv ℝ (utsMgGrad f) z k).im = fderiv ℝ (fderiv ℝ f) z k I := by
  rw [(uts_mg_grad_hasFDerivAt hf).fderiv, ← graphSlope_fderiv hf, ← graphSlope_fderiv hf]
  simp

theorem uts_mg_grad_contDiffAt {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1 (utsMgGrad f) z := by
  have e : utsMgGrad f = fun x => ofRealCLM (graphSlope f 1 x) + graphSlope f I x • I := by
    funext x
    rw [uts_mg_grad_eq]
    rfl
  rw [e]
  exact (ofRealCLM.contDiff.contDiffAt.comp z (graphSlope_smooth hf 1)).add
    ((graphSlope_smooth hf I).smul contDiffAt_const)

theorem uts_mg_conj_exp_contDiff : ContDiff ℝ ∞ (fun ζ : ℂ => (starRingEnd ℂ) (exp (-ζ))) := by
  have e : ContDiff ℝ ∞ (fun ζ : ℂ => exp (-ζ)) :=
    ((show ContDiff ℂ ∞ exp from Complex.contDiff_exp).restrict_scalars ℝ).comp contDiff_neg
  exact conjCLE.contDiff.comp e

/-- The slope field is `C¹` where the height function is `C²`. -/
theorem uts_mg_slope_contDiffAt {u : ℂ → ℝ} {ζ : ℂ} (hu : ContDiffAt ℝ 2 u ζ) :
    ContDiffAt ℝ 1 (utsMgSlope u) ζ :=
  ((uts_mg_conj_exp_contDiff.of_le (by simp)).contDiffAt).mul (uts_mg_grad_contDiffAt hu)

theorem uts_mg_slope_norm (u : ℂ → ℝ) (ζ : ℂ) :
    ‖utsMgSlope u ζ‖ = Real.exp (-ζ.re) * ‖utsMgGrad u ζ‖ := by
  rw [utsMgSlope, norm_mul, Complex.norm_conj, Complex.norm_exp, neg_re]

/-- **The branch slope.** The Cartesian slope of the branch `u ∘ logarithmicGraphBranch ζ`
at `x` is the log slope at the branch point. -/
theorem uts_mg_branch_slope {u : ℂ → ℝ} {ζ x : ℂ} (hx : x ∈ ball (0 : ℂ) (‖exp ζ‖ / 2))
    (hu : DifferentiableAt ℝ u (logarithmicGraphBranch ζ x)) :
    utsMgGrad (u ∘ logarithmicGraphBranch ζ) x = utsMgSlope u (logarithmicGraphBranch ζ x) := by
  have hd : fderiv ℝ (u ∘ logarithmicGraphBranch ζ) x =
      (fderiv ℝ u (logarithmicGraphBranch ζ x)).comp
        (sublinearSepExpDeriv (-(logarithmicGraphBranch ζ x))) :=
    (hu.hasFDerivAt.comp x (sublinear_sep_branch_hasFDerivAt hx)).fderiv
  unfold utsMgSlope utsMgGrad
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, sublinear_sep_expDeriv_apply, one_mul]
  set y := logarithmicGraphBranch ζ x
  set L := fderiv ℝ u y
  set c := exp (-y)
  have e1 : L c = c.re * L 1 + c.im * L I := by
    rw [real_linear_complex_expansion L c, smul_eq_mul, smul_eq_mul]
  have e2 : L (I * c) = -c.im * L 1 + c.re * L I := by
    rw [real_linear_complex_expansion L (I * c), smul_eq_mul, smul_eq_mul]
    simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add]
  rw [e1, e2]
  apply Complex.ext
  · simp only [mul_re, conj_re, conj_im]
    ring
  · simp only [mul_im, conj_re, conj_im]
    ring

/-- **Derivative of the branch slope.** `D(∇ũ)(0) k = D v(ζ) (k e^{-ζ})`. -/
theorem uts_mg_branch_slope_fderiv {u : ℂ → ℝ} {ζ : ℂ}
    (smooth : ∀ z ∈ ball ζ 1, ContDiffAt ℝ ∞ u z) (k : ℂ) :
    fderiv ℝ (utsMgGrad (u ∘ logarithmicGraphBranch ζ)) 0 k =
      fderiv ℝ (utsMgSlope u) ζ (k * exp (-ζ)) := by
  have rpos : 0 < ‖exp ζ‖ / 2 := by
    have := norm_pos_iff.mpr (exp_ne_zero ζ)
    positivity
  have zero : (0 : ℂ) ∈ ball (0 : ℂ) (‖exp ζ‖ / 2) := mem_ball_self rpos
  have germ : utsMgGrad (u ∘ logarithmicGraphBranch ζ) =ᶠ[𝓝 0]
      (utsMgSlope u) ∘ logarithmicGraphBranch ζ := by
    filter_upwards [isOpen_ball.mem_nhds zero] with x hx
    exact uts_mg_branch_slope hx
      ((smooth _ (logarithmicGraphBranch_control hx).1).differentiableAt (by simp))
  have center := logarithmicGraphBranch_center ζ
  have hv : DifferentiableAt ℝ (utsMgSlope u) (logarithmicGraphBranch ζ 0) := by
    rw [center]
    exact (uts_mg_slope_contDiffAt ((smooth ζ (mem_ball_self one_pos)).of_le (by simp))).differentiableAt
      one_ne_zero
  have hcomp := hv.hasFDerivAt.comp (0 : ℂ) (sublinear_sep_branch_hasFDerivAt zero)
  rw [germ.fderiv_eq, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, sublinear_sep_expDeriv_apply, center]

/-- The log derivative of the slope through the Cartesian Hessian: `D v(ζ) h = D(∇ũ)(0)(h e^ζ)`. -/
theorem uts_mg_slope_fderiv_eq {u : ℂ → ℝ} {ζ : ℂ}
    (smooth : ∀ z ∈ ball ζ 1, ContDiffAt ℝ ∞ u z) (h : ℂ) :
    fderiv ℝ (utsMgSlope u) ζ h =
      fderiv ℝ (utsMgGrad (u ∘ logarithmicGraphBranch ζ)) 0 (h * exp ζ) := by
  rw [uts_mg_branch_slope_fderiv smooth, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- **Lemma S2 (the minimal-surface source).** `‖D v 1 - i D v i‖ ≤ ‖v‖² H`. -/
theorem uts_mg_source_bound {u : ℂ → ℝ} {ζ : ℂ}
    (smooth : ∀ z ∈ ball ζ 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball ζ 1, coordinateMeanCurvature (logarithmicGraph u) z = 0) :
    ‖fderiv ℝ (utsMgSlope u) ζ 1 - I * fderiv ℝ (utsMgSlope u) ζ I‖ ≤
      ‖utsMgSlope u ζ‖ ^ 2 * utsMgHess u ζ := by
  have rpos : 0 < ‖exp ζ‖ / 2 := by
    have := norm_pos_iff.mpr (exp_ne_zero ζ)
    positivity
  have zero : (0 : ℂ) ∈ ball (0 : ℂ) (‖exp ζ‖ / 2) := mem_ball_self rpos
  have data := logarithmic_minimal_graph_cartesian_branch smooth minimal
  set w := u ∘ logarithmicGraphBranch ζ with hw
  have sw : ContDiffAt ℝ ∞ w 0 := (data 0 zero).1
  have mse : MinimalGraphEquation w 0 := (data 0 zero).2.1
  have s2 : ContDiffAt ℝ 2 w 0 := sw.of_le (by simp)
  set D := fderiv ℝ (utsMgSlope u) ζ with hD
  set M := fderiv ℝ (utsMgGrad w) 0 with hM
  have DM (h : ℂ) : D h = M (h * exp ζ) := uts_mg_slope_fderiv_eq smooth h
  -- entries of the Hessian
  have reim (k : ℂ) := uts_mg_grad_fderiv_re_im s2 k
  set Q := fderiv ℝ (fderiv ℝ w) 0 with hQ
  have symm : Q I 1 = Q 1 I := (s2.isSymmSndFDerivAt (by simp)).eq I 1
  -- the slope at the centre
  have center := logarithmicGraphBranch_center ζ
  have S0 : utsMgGrad w 0 = utsMgSlope u ζ := by
    have h := uts_mg_branch_slope zero
      ((smooth _ (logarithmicGraphBranch_control zero).1).differentiableAt (by simp))
    rw [center] at h
    exact h
  -- the minimal graph equation in entries
  set p := fderiv ℝ w 0 1 with hp
  set q := fderiv ℝ w 0 I with hq
  have eq : (1 + q ^ 2) * Q 1 1 - 2 * p * q * Q 1 I + (1 + p ^ 2) * Q I I = 0 := by
    have h := mse
    unfold MinimalGraphEquation at h
    have g1 : fderiv ℝ (graphSlope w 1) 0 1 = Q 1 1 := graphSlope_fderiv s2 1 1
    have g2 : fderiv ℝ (graphSlope w I) 0 1 = Q 1 I := graphSlope_fderiv s2 I 1
    have g3 : fderiv ℝ (graphSlope w I) 0 I = Q I I := graphSlope_fderiv s2 I I
    simp only [g1, g2, g3] at h
    exact h
  -- M in entries
  have M1re : (M 1).re = Q 1 1 := (reim 1).1
  have M1im : (M 1).im = Q 1 I := (reim 1).2
  have MIre : (M I).re = Q I 1 := (reim I).1
  have MIim : (M I).im = Q I I := (reim I).2
  have Mexp (k : ℂ) : M k = k.re • M 1 + k.im • M I := real_linear_complex_expansion M k
  -- the trace identity
  set z₀ := exp ζ with hz₀
  set τ := Q 1 1 + Q I I with hτ
  have trace : D 1 - I * D I = (τ : ℂ) * z₀ := by
    rw [DM, DM, one_mul, Mexp z₀, Mexp (I * z₀)]
    apply Complex.ext
    · simp only [sub_re, add_re, smul_re, mul_re, mul_im, I_re, I_im, add_im, smul_im,
        smul_eq_mul, ofReal_re, ofReal_im, M1re, M1im, MIre, MIim, symm]
      ring
    · simp only [sub_im, add_im, smul_im, mul_re, mul_im, I_re, I_im, add_re, smul_re,
        smul_eq_mul, ofReal_re, ofReal_im, M1re, M1im, MIre, MIim, symm]
      ring
  -- the quadratic form at the slope
  set S := utsMgGrad w 0 with hS
  have Sre : S.re = p := rfl
  have Sim : S.im = q := rfl
  have quad : (1 + ‖S‖ ^ 2) * τ = ((starRingEnd ℂ) S * M S).re := by
    rw [Mexp S]
    have nS : ‖S‖ ^ 2 = p ^ 2 + q ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Sre, Sim]
      ring
    rw [nS]
    simp only [mul_re, conj_re, conj_im, add_re, add_im, smul_re, smul_im, smul_eq_mul,
      M1re, M1im, MIre, MIim, Sre, Sim, symm]
    rw [hτ]
    linear_combination eq
  -- bounds
  have MS : M S = D (S * exp (-ζ)) := by
    rw [DM, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hρ : 0 < ‖z₀‖ := norm_pos_iff.mpr (exp_ne_zero ζ)
  have normexp : ‖exp (-ζ)‖ * ‖z₀‖ = 1 := by
    rw [hz₀, ← norm_mul, ← exp_add, neg_add_cancel, exp_zero, norm_one]
  have bound1 : |(1 + ‖S‖ ^ 2) * τ| ≤ ‖S‖ * (‖D‖ * (‖S‖ * ‖exp (-ζ)‖)) := by
    rw [quad]
    calc |((starRingEnd ℂ) S * M S).re| ≤ ‖(starRingEnd ℂ) S * M S‖ := Complex.abs_re_le_norm _
      _ = ‖S‖ * ‖M S‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖S‖ * (‖D‖ * (‖S‖ * ‖exp (-ζ)‖)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [MS]
          exact (D.le_opNorm _).trans (by rw [norm_mul])
  have pos : 0 < 1 + ‖S‖ ^ 2 := by positivity
  have bound2 : |τ| * ‖z₀‖ ≤ ‖S‖ ^ 2 * ‖D‖ := by
    rw [abs_mul, abs_of_pos pos] at bound1
    have h1 : |τ| ≤ ‖S‖ ^ 2 * ‖D‖ * ‖exp (-ζ)‖ := by
      have h2 : (1 + ‖S‖ ^ 2) * |τ| ≥ |τ| := by nlinarith [abs_nonneg τ, sq_nonneg ‖S‖]
      calc |τ| ≤ (1 + ‖S‖ ^ 2) * |τ| := h2
        _ ≤ ‖S‖ * (‖D‖ * (‖S‖ * ‖exp (-ζ)‖)) := bound1
        _ = ‖S‖ ^ 2 * ‖D‖ * ‖exp (-ζ)‖ := by ring
    calc |τ| * ‖z₀‖ ≤ ‖S‖ ^ 2 * ‖D‖ * ‖exp (-ζ)‖ * ‖z₀‖ :=
          mul_le_mul_of_nonneg_right h1 hρ.le
      _ = ‖S‖ ^ 2 * ‖D‖ * (‖exp (-ζ)‖ * ‖z₀‖) := by ring
      _ = ‖S‖ ^ 2 * ‖D‖ := by rw [normexp, mul_one]
  rw [trace, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← S0]
  exact bound2

/-- Polarization for a symmetric bilinear form: `|Q x y| ≤ 2 K` for `‖x‖, ‖y‖ ≤ 1`. -/
theorem uts_mg_polarization (Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (symm : ∀ x y, Q x y = Q y x) {K : ℝ}
    (hK : ∀ d : ℂ, ‖d‖ ≤ 1 → |Q d d| ≤ K) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |Q x y| ≤ 2 * K := by
  have half (z : ℂ) (hz : ‖z‖ ≤ 2) : |Q z z| ≤ 4 * K := by
    have hz' : ‖((1 / 2 : ℝ) • z)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have e : Q z z = 4 * Q ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • z) := by
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := hK _ hz'
    linarith
  have plus : ‖x + y‖ ≤ 2 := (norm_add_le x y).trans (by linarith)
  have minus : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
  have polar : 4 * Q x y = Q (x + y) (x + y) - Q (x - y) (x - y) := by
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
    rw [symm y x]
    ring
  have h1 := half _ plus
  have h2 := half _ minus
  have h3 : |4 * Q x y| ≤ 8 * K := by
    rw [polar]
    calc |Q (x + y) (x + y) - Q (x - y) (x - y)|
        ≤ |Q (x + y) (x + y)| + |Q (x - y) (x - y)| := abs_sub _ _
      _ ≤ 8 * K := by linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h3
  linarith

/-- **Corollary P_log (the log Heinz bound).** If `‖v‖ ≤ 1/3` and `‖v - c‖ ≤ η` on the unit
disk around `ζ`, then `H(ζ) ≤ 21504 η`. -/
theorem uts_mg_hess_le_osc {u : ℂ → ℝ} {ζ c : ℂ} {η : ℝ}
    (smooth : ∀ z ∈ ball ζ 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball ζ 1, coordinateMeanCurvature (logarithmicGraph u) z = 0)
    (slope : ∀ z ∈ ball ζ 1, ‖utsMgSlope u z‖ ≤ 1 / 3)
    (osc : ∀ z ∈ ball ζ 1, ‖utsMgSlope u z - c‖ ≤ η) :
    utsMgHess u ζ ≤ 21504 * η := by
  have hρ : 0 < ‖exp ζ‖ := norm_pos_iff.mpr (exp_ne_zero ζ)
  set ρ := ‖exp ζ‖ with hρdef
  have R2 : 0 < ρ / 2 := by positivity
  have zero : (0 : ℂ) ∈ ball (0 : ℂ) (ρ / 2) := mem_ball_self R2
  have hη : 0 ≤ η := (norm_nonneg _).trans (osc ζ (mem_ball_self one_pos))
  have data := logarithmic_minimal_graph_cartesian_branch smooth minimal
  set w := u ∘ logarithmicGraphBranch ζ with hw
  have inBall (x : ℂ) (hx : x ∈ ball (0 : ℂ) (ρ / 2)) : logarithmicGraphBranch ζ x ∈ ball ζ 1 :=
    (logarithmicGraphBranch_control hx).1
  have gradEq (x : ℂ) (hx : x ∈ ball (0 : ℂ) (ρ / 2)) :
      utsMgGrad w x = utsMgSlope u (logarithmicGraphBranch ζ x) :=
    uts_mg_branch_slope hx ((smooth _ (inBall x hx)).differentiableAt (by simp))
  have center := logarithmicGraphBranch_center ζ
  -- Lemma P on the Cartesian disk of radius `ρ/2`
  have lemmaP (d : ℂ) (hd : ‖d‖ ≤ 1) :
      |fderiv ℝ (fun x => fderiv ℝ w x d) 0 d| ≤ 1792 * (2 * η) / (ρ / 2) := by
    apply uts_mg_oscillation_hessian R2 (fun x hx => (data x hx).1) (fun x hx => (data x hx).2.1)
      (fun x hx => by rw [gradEq x hx]; exact slope _ (inBall x hx))
      (fun x hx => by
        have hx' : x ∈ ball (0 : ℂ) (ρ / 2) := ball_subset_ball (by linarith) hx
        rw [gradEq x hx', gradEq 0 zero, center]
        calc ‖utsMgSlope u (logarithmicGraphBranch ζ x) - utsMgSlope u ζ‖
            ≤ ‖utsMgSlope u (logarithmicGraphBranch ζ x) - c‖ + ‖c - utsMgSlope u ζ‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖utsMgSlope u (logarithmicGraphBranch ζ x) - c‖ + ‖utsMgSlope u ζ - c‖ := by
              rw [norm_sub_rev c]
          _ ≤ η + η := add_le_add (osc _ (inBall x hx')) (osc ζ (mem_ball_self one_pos))
          _ = 2 * η := by ring)
      hd
  set K := 1792 * (2 * η) / (ρ / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have s2 : ContDiffAt ℝ 2 w 0 := (data 0 zero).1.of_le (by simp)
  set Q := fderiv ℝ (fderiv ℝ w) 0 with hQ
  have symm : ∀ x y, Q x y = Q y x := fun x y => (s2.isSymmSndFDerivAt (by simp)).eq x y
  have diag (d : ℂ) (hd : ‖d‖ ≤ 1) : |Q d d| ≤ K := by
    have h := lemmaP d hd
    rwa [show fderiv ℝ (fun x => fderiv ℝ w x d) 0 d = Q d d from graphSlope_fderiv s2 d d] at h
  set M := fderiv ℝ (utsMgGrad w) 0 with hM
  have unit (k : ℂ) (hk : ‖k‖ ≤ 1) : ‖M k‖ ≤ 3 * K := by
    have re := (uts_mg_grad_fderiv_re_im s2 k).1
    have im := (uts_mg_grad_fderiv_re_im s2 k).2
    have b1 := uts_mg_polarization Q symm diag hk (by simp : ‖(1 : ℂ)‖ ≤ 1)
    have b2 := uts_mg_polarization Q symm diag hk (by simp : ‖I‖ ≤ 1)
    have sq : ‖M k‖ ^ 2 ≤ (3 * K) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, re, im]
      have c1 : Q k 1 * Q k 1 ≤ (2 * K) ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
      have c2 : Q k I * Q k I ≤ (2 * K) ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp sq
  have scaled (k : ℂ) : ‖M k‖ ≤ 3 * K * ‖k‖ := by
    rcases eq_or_ne k 0 with h0 | h0
    · rw [h0, map_zero, norm_zero, mul_zero]
    · have hk : 0 < ‖k‖ := norm_pos_iff.mpr h0
      set k' := (‖k‖⁻¹ : ℝ) • k with hk'
      have e : M k = ‖k‖ • M k' := by
        rw [hk', map_smul, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
      have hu : ‖k'‖ ≤ 1 := by
        rw [hk', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk), inv_mul_cancel₀ hk.ne']
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      have := unit _ hu
      nlinarith
  unfold utsMgHess
  have bound : ‖fderiv ℝ (utsMgSlope u) ζ‖ ≤ 3 * K * ρ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    rw [uts_mg_slope_fderiv_eq smooth h]
    calc ‖M (h * exp ζ)‖ ≤ 3 * K * ‖h * exp ζ‖ := scaled _
      _ = 3 * K * ρ * ‖h‖ := by rw [norm_mul, hρdef]; ring
  calc ‖fderiv ℝ (utsMgSlope u) ζ‖ ≤ 3 * K * ρ := bound
    _ = 21504 * η := by rw [hK]; field_simp; ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_grad_hasFDerivAt
#print axioms TwoAxisHelicoid.uts_mg_slope_contDiffAt
#print axioms TwoAxisHelicoid.uts_mg_branch_slope
#print axioms TwoAxisHelicoid.uts_mg_branch_slope_fderiv
#print axioms TwoAxisHelicoid.uts_mg_slope_fderiv_eq
#print axioms TwoAxisHelicoid.uts_mg_source_bound
#print axioms TwoAxisHelicoid.uts_mg_polarization
#print axioms TwoAxisHelicoid.uts_mg_hess_le_osc
