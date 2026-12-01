import TwoAxisHelicoid.GradientResetLogForms
import TwoAxisHelicoid.MinimalGraphHessianCurvature
import TwoAxisHelicoid.LogarithmicGraphCurvature

/-!
# Gradient reset applications, part 1: the angular derivative from the Hessian

Task key `gr2`: gap 2 of the `grlean` report
(`audit/independent-annals-20261127/frontier-batch-2-results-20261129.md`) and study
`audit/independent-annals-20261127/gradient-reset-study.md`, §2.3 and §4.2 (a).

Theorem GR and Corollary GR-IV (`gradient_reset_slit_annulus`, `gradient_reset_cm4`) take the
angular bound `|∂_θ v| ≤ α` for the log gradient `v = gradientResetLogGrad u` as a hypothesis.
CM state it as `ρ |Hess u| ≤ α`, where `Hess u` is the Hessian of the Cartesian height function
and `ρ = |e^ζ| = e^{Re ζ}`. This module proves the chain rule behind that implication.

* `gradient_reset_app_logGrad_eq`: if `u = f(e^y - c)` near `ζ` (a Cartesian representation of
  the sheet; for instance the centred branch `f = u ∘ logarithmicGraphBranch ζ`, `c = e^ζ`), then
  `v(ζ) = ∇f(e^ζ - c)`.
* `gradient_reset_app_angular_eq`: `∂_θ v(ζ) = D(∇f)(e^ζ - c)(i e^ζ)`.
* `gradient_reset_app_bilinear_bound` (polarization): a symmetric bilinear form on `ℂ` with
  `|B(d,d)| ≤ M` for `‖d‖ ≤ 1` has `|B(e,f)| ≤ M ‖e‖ ‖f‖`.
* `gradient_reset_app_cartGrad_fderiv_norm_le`: `|D(∇f)(x) k| ≤ M ‖k‖` when every second
  directional derivative `|∂²_d f(x)|`, `‖d‖ ≤ 1`, is at most `M`.
* `gradient_reset_app_angular_of_hessian` (**the chain-rule lemma**):
  `|∂_θ v(ζ)| ≤ M e^{Re ζ}`; `gradient_reset_app_angular_of_branch_hessian` is the instance for
  the centred branch and `gradient_reset_app_angular_of_rho_hessian` the form
  `ρ |Hess u| ≤ α ⇒ |∂_θ v| ≤ α`.
* `gradient_reset_app_angular_of_curvature` (study §4.2 (a)): on a smooth minimal log-graph with
  `|v(ζ)| ≤ 1/2`, `|∂_θ v(ζ)| ≤ 7 ρ √(-K)` (`minimal_graph_second_derivative_le_curvature`,
  `logarithmic_graph_branch_curvature`). Since `|A|² = -2K` on a minimal surface this is
  `≤ (7/√2) ρ |A| ≤ 5 ρ |A|`.

Here `|Hess u| ≤ M` is the bound on every second directional derivative along unit vectors,
i.e. the operator norm of the (symmetric) Hessian; it is implied by the Hilbert–Schmidt bound.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric
open scoped ComplexConjugate Topology ContDiff

/-- `|∇f(x)|² = f_x² + f_y²`. -/
theorem gradient_reset_app_cartGrad_norm_sq (f : ℂ → ℝ) (x : ℂ) :
    ‖gradientResetCartGrad f x‖ ^ 2 = fderiv ℝ f x 1 ^ 2 + fderiv ℝ f x I ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [gradientResetCartGrad, graphSlope]
  ring

/-- If `u = f(e^y - c)` near `ζ`, then the log gradient of `u` at `ζ` is the Cartesian gradient
of `f` at `e^ζ - c`. -/
theorem gradient_reset_app_logGrad_eq {u f : ℂ → ℝ} {c ζ : ℂ}
    (rep : u =ᶠ[𝓝 ζ] fun y => f (exp y - c)) (hf : DifferentiableAt ℝ f (exp ζ - c)) :
    gradientResetLogGrad u ζ = gradientResetCartGrad f (exp ζ - c) := by
  have hg : HasFDerivAt (fun y : ℂ => exp y - c) (sublinearSepExpDeriv ζ) ζ :=
    (sublinear_sep_exp_hasFDerivAt ζ).sub_const c
  have hd : fderiv ℝ u ζ = (fderiv ℝ f (exp ζ - c)).comp (sublinearSepExpDeriv ζ) :=
    rep.fderiv_eq.trans (hf.hasFDerivAt.comp ζ hg).fderiv
  have h1 : fderiv ℝ u ζ 1 =
      (exp ζ).re * fderiv ℝ f (exp ζ - c) 1 + (exp ζ).im * fderiv ℝ f (exp ζ - c) I := by
    rw [hd, ContinuousLinearMap.comp_apply, sublinear_sep_expDeriv_apply, one_mul]
    exact (sublinear_sep_rotate_apply _ ζ).1
  have hI : fderiv ℝ u ζ I =
      -(exp ζ).im * fderiv ℝ f (exp ζ - c) 1 + (exp ζ).re * fderiv ℝ f (exp ζ - c) I := by
    rw [hd, ContinuousLinearMap.comp_apply, sublinear_sep_expDeriv_apply]
    exact (sublinear_sep_rotate_apply _ ζ).2
  have hne : conj (exp ζ) ≠ 0 := (map_ne_zero _).mpr (exp_ne_zero ζ)
  rw [gradientResetLogGrad, div_eq_iff hne]
  apply Complex.ext
  · simp only [gradientResetCartGrad, graphSlope, mul_re, conj_re, conj_im, h1]
    ring
  · simp only [gradientResetCartGrad, graphSlope, mul_im, conj_re, conj_im, hI]
    ring

/-- **The angular derivative of the log gradient**: if `u = f(e^y - c)` near `ζ` with `f`
of class `C²`, then `∂_θ v(ζ) = D(∇f)(e^ζ - c)(i e^ζ)`. -/
theorem gradient_reset_app_angular_eq {u f : ℂ → ℝ} {c ζ : ℂ}
    (rep : u =ᶠ[𝓝 ζ] fun y => f (exp y - c)) (hf : ContDiffAt ℝ 2 f (exp ζ - c)) :
    fderiv ℝ (gradientResetLogGrad u) ζ I =
      fderiv ℝ (gradientResetCartGrad f) (exp ζ - c) (I * exp ζ) := by
  have hcont : ContinuousAt (fun y : ℂ => exp y - c) ζ :=
    (continuous_exp.sub continuous_const).continuousAt
  have hfd : ∀ᶠ y in 𝓝 ζ, DifferentiableAt ℝ f (exp y - c) :=
    hcont.eventually ((hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num))
  have germ : gradientResetLogGrad u =ᶠ[𝓝 ζ] fun y => gradientResetCartGrad f (exp y - c) := by
    filter_upwards [rep.eventuallyEq_nhds, hfd] with y hy hdy
    exact gradient_reset_app_logGrad_eq hy hdy
  have hd0 :=
    ((gradient_reset_cartGrad_contDiffAt hf).differentiableAt one_ne_zero).hasFDerivAt.comp ζ
      ((sublinear_sep_exp_hasFDerivAt ζ).sub_const c)
  have hd : HasFDerivAt (fun y => gradientResetCartGrad f (exp y - c))
      ((fderiv ℝ (gradientResetCartGrad f) (exp ζ - c)).comp (sublinearSepExpDeriv ζ)) ζ := hd0
  rw [germ.fderiv_eq, hd.fderiv, ContinuousLinearMap.comp_apply, sublinear_sep_expDeriv_apply]

/-- The derivative of the Cartesian gradient is the Hessian:
`D(∇f)(x) k = (D²f(x)(k, 1), D²f(x)(k, i))`. -/
theorem gradient_reset_app_cartGrad_fderiv {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x)
    (k : ℂ) :
    fderiv ℝ (gradientResetCartGrad f) x k =
      ⟨fderiv ℝ (fderiv ℝ f) x k 1, fderiv ℝ (fderiv ℝ f) x k I⟩ := by
  have hw : HasDerivAt (fun s : ℝ => gradientResetCartGrad f (x + s • k))
      ⟨fderiv ℝ (graphSlope f 1) x k, fderiv ℝ (graphSlope f I) x k⟩ 0 :=
    equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
      ((graph_line_deriv ((graphSlope_smooth hf 1).differentiableAt one_ne_zero) k).prodMk
        (graph_line_deriv ((graphSlope_smooth hf I).differentiableAt one_ne_zero) k))
  have hdiff := (gradient_reset_cartGrad_contDiffAt hf).differentiableAt one_ne_zero
  rw [(graph_line_deriv hdiff k).unique hw, graphSlope_fderiv hf, graphSlope_fderiv hf]

/-- **Polarization.** A symmetric bilinear form on `ℂ` bounded by `M` on the diagonal of the
unit ball satisfies `|B(e,f)| ≤ M ‖e‖ ‖f‖`. -/
theorem gradient_reset_app_bilinear_bound {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {M : ℝ}
    (symm : ∀ e f, B e f = B f e) (diag : ∀ d : ℂ, ‖d‖ ≤ 1 → |B d d| ≤ M) (e f : ℂ) :
    |B e f| ≤ M * (‖e‖ * ‖f‖) := by
  -- homogeneity: `|B(d,d)| ≤ M ‖d‖²`
  have quad : ∀ d : ℂ, |B d d| ≤ M * ‖d‖ ^ 2 := by
    intro d
    rcases eq_or_ne d 0 with hd | hd
    · rw [hd]; simp
    · have hn0 : ‖d‖ ≠ 0 := (norm_pos_iff.mpr hd).ne'
      have h1 : ‖(‖d‖⁻¹ : ℝ) • d‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn0]
      have e1 : B ((‖d‖⁻¹ : ℝ) • d) ((‖d‖⁻¹ : ℝ) • d) = ‖d‖⁻¹ * (‖d‖⁻¹ * B d d) := by
        simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      have h2 := diag _ h1
      rw [e1, abs_mul, abs_mul, abs_inv, abs_norm] at h2
      have e2 : ‖d‖ ^ 2 * (‖d‖⁻¹ * (‖d‖⁻¹ * |B d d|)) = |B d d| := by
        have : ‖d‖ ^ 2 * (‖d‖⁻¹ * (‖d‖⁻¹ * |B d d|)) =
            (‖d‖ * ‖d‖⁻¹) * (‖d‖ * ‖d‖⁻¹) * |B d d| := by ring
        rw [this, mul_inv_cancel₀ hn0, one_mul, one_mul]
      rw [← e2, mul_comm M]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  -- polarization and the parallelogram law
  have polar : ∀ x y : ℂ, 4 * B x y = B (x + y) (x + y) - B (x - y) (x - y) := by
    intro x y
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
    rw [symm y x]
    ring
  have para : ∀ x y : ℂ, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im]
    ring
  rcases eq_or_ne e 0 with he | he
  · rw [he]; simp
  rcases eq_or_ne f 0 with hf | hf
  · rw [hf]; simp
  have hne0 : ‖e‖ ≠ 0 := (norm_pos_iff.mpr he).ne'
  have hnf0 : ‖f‖ ≠ 0 := (norm_pos_iff.mpr hf).ne'
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = (‖e‖⁻¹ : ℝ) • e := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y = (‖f‖⁻¹ : ℝ) • f := ⟨_, rfl⟩
  have ux : ‖x‖ = 1 := by
    rw [hx, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne0]
  have uy : ‖y‖ = 1 := by
    rw [hy, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnf0]
  have hab : M * ‖x + y‖ ^ 2 + M * ‖x - y‖ ^ 2 = 4 * M := by
    rw [← mul_add, para, ux, uy]; ring
  have q1 := abs_le.mp (quad (x + y))
  have q2 := abs_le.mp (quad (x - y))
  have h4 := polar x y
  have hX : |B x y| ≤ M := by
    rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  have e3 : B x y = ‖e‖⁻¹ * (‖f‖⁻¹ * B e f) := by
    rw [hx, hy]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  have e4 : B e f = ‖e‖ * ‖f‖ * B x y := by
    rw [e3]
    have : ‖e‖ * ‖f‖ * (‖e‖⁻¹ * (‖f‖⁻¹ * B e f)) = (‖e‖ * ‖e‖⁻¹) * (‖f‖ * ‖f‖⁻¹) * B e f := by
      ring
    rw [this, mul_inv_cancel₀ hne0, mul_inv_cancel₀ hnf0, one_mul, one_mul]
  rw [e4, abs_mul, abs_mul, abs_norm, abs_norm]
  calc ‖e‖ * ‖f‖ * |B x y| ≤ ‖e‖ * ‖f‖ * M := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = M * (‖e‖ * ‖f‖) := by ring

/-- `|D(∇f)(x) k| ≤ M ‖k‖` when `|∂²_d f(x)| ≤ M` for every `‖d‖ ≤ 1`. -/
theorem gradient_reset_app_cartGrad_fderiv_norm_le {f : ℂ → ℝ} {x : ℂ} {M : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (hess : ∀ d : ℂ, ‖d‖ ≤ 1 → |fderiv ℝ (fun y => fderiv ℝ f y d) x d| ≤ M) (k : ℂ) :
    ‖fderiv ℝ (gradientResetCartGrad f) x k‖ ≤ M * ‖k‖ := by
  obtain ⟨B, hB⟩ : ∃ B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, B = fderiv ℝ (fderiv ℝ f) x := ⟨_, rfl⟩
  have symm : ∀ e e', B e e' = B e' e := fun e e' => by
    rw [hB]; exact (hf.isSymmSndFDerivAt (by simp)).eq e e'
  have diag : ∀ d : ℂ, ‖d‖ ≤ 1 → |B d d| ≤ M := by
    intro d hd
    have h := hess d hd
    have e : fderiv ℝ (fun y => fderiv ℝ f y d) x d = B d d := by
      rw [hB]; exact graphSlope_fderiv hf d d
    rwa [e] at h
  have hM : 0 ≤ M := (abs_nonneg _).trans (diag 0 (by simp))
  rw [gradient_reset_app_cartGrad_fderiv hf k, ← hB]
  obtain ⟨V, hV⟩ : ∃ V : ℂ, V = ⟨B k 1, B k I⟩ := ⟨_, rfl⟩
  rw [← hV]
  have hre : V.re = B k 1 := by rw [hV]
  have him : V.im = B k I := by rw [hV]
  have hsq : ‖V‖ ^ 2 = B k V := by
    rw [real_linear_complex_expansion (B k) V, Complex.sq_norm, Complex.normSq_apply,
      smul_eq_mul, smul_eq_mul, hre, him]
  have hle : ‖V‖ ^ 2 ≤ M * ‖k‖ * ‖V‖ := by
    rw [hsq]
    calc B k V ≤ |B k V| := le_abs_self _
      _ ≤ M * (‖k‖ * ‖V‖) := gradient_reset_app_bilinear_bound symm diag k V
      _ = M * ‖k‖ * ‖V‖ := by ring
  rcases eq_or_lt_of_le (norm_nonneg V) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact hle) hpos

/-- **The chain-rule lemma** (`ρ |Hess u| ≤ α ⇒ |∂_θ v| ≤ α`): if `u = f(e^y - c)` near `ζ`,
`f` is `C²` and every second directional derivative of `f` at `e^ζ - c` along a unit vector is
at most `M`, then `|∂_θ v(ζ)| ≤ M e^{Re ζ}`. -/
theorem gradient_reset_app_angular_of_hessian {u f : ℂ → ℝ} {c ζ : ℂ} {M : ℝ}
    (rep : u =ᶠ[𝓝 ζ] fun y => f (exp y - c)) (hf : ContDiffAt ℝ 2 f (exp ζ - c))
    (hess : ∀ d : ℂ, ‖d‖ ≤ 1 → |fderiv ℝ (fun y => fderiv ℝ f y d) (exp ζ - c) d| ≤ M) :
    ‖fderiv ℝ (gradientResetLogGrad u) ζ I‖ ≤ M * Real.exp ζ.re := by
  rw [gradient_reset_app_angular_eq rep hf]
  have h := gradient_reset_app_cartGrad_fderiv_norm_le hf hess (I * exp ζ)
  rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp] at h

/-- The centred Cartesian branch represents `u` near `a`. -/
theorem gradient_reset_app_branch_rep (u : ℂ → ℝ) (a : ℂ) :
    u =ᶠ[𝓝 a] fun y => (u ∘ logarithmicGraphBranch a) (exp y - exp a) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with y hy
  simp only [Function.comp_apply, sublinear_sep_branch_exp hy]

theorem gradient_reset_app_branch_contDiffAt {u : ℂ → ℝ} {a : ℂ} (hu : ContDiffAt ℝ 2 u a) :
    ContDiffAt ℝ 2 (u ∘ logarithmicGraphBranch a) 0 := by
  have rp : 0 < ‖exp a‖ / 2 := by
    have := norm_pos_iff.mpr (exp_ne_zero a)
    positivity
  have hb : ContDiffAt ℝ 2 (logarithmicGraphBranch a) 0 :=
    (logarithmicGraphBranch_control (mem_ball_self rp)).2.1.contDiffAt.restrict_scalars ℝ
  have hu' : ContDiffAt ℝ 2 u (logarithmicGraphBranch a 0) := by
    rw [logarithmicGraphBranch_center]; exact hu
  exact hu'.comp 0 hb

/-- **The chain-rule lemma, centred branch**: `|∂_θ v(ζ)| ≤ M e^{Re ζ}` when every second
directional derivative at `0` of the Cartesian branch `u ∘ logarithmicGraphBranch ζ` along a unit
vector is at most `M`. -/
theorem gradient_reset_app_angular_of_branch_hessian {u : ℂ → ℝ} {ζ : ℂ} {M : ℝ}
    (hu : ContDiffAt ℝ 2 u ζ)
    (hess : ∀ d : ℂ, ‖d‖ ≤ 1 →
      |fderiv ℝ (fun y => fderiv ℝ (u ∘ logarithmicGraphBranch ζ) y d) 0 d| ≤ M) :
    ‖fderiv ℝ (gradientResetLogGrad u) ζ I‖ ≤ M * Real.exp ζ.re := by
  have h0 : exp ζ - exp ζ = 0 := sub_self _
  refine gradient_reset_app_angular_of_hessian (gradient_reset_app_branch_rep u ζ) ?_ ?_
  · rw [h0]; exact gradient_reset_app_branch_contDiffAt hu
  · rw [h0]; exact hess

/-- **`ρ |Hess u| ≤ α ⇒ |∂_θ v| ≤ α`**, with `ρ = e^{Re ζ}` and `Hess u` the Hessian of the
centred Cartesian branch. -/
theorem gradient_reset_app_angular_of_rho_hessian {u : ℂ → ℝ} {ζ : ℂ} {α : ℝ}
    (hu : ContDiffAt ℝ 2 u ζ)
    (hess : ∀ d : ℂ, ‖d‖ ≤ 1 → Real.exp ζ.re *
      |fderiv ℝ (fun y => fderiv ℝ (u ∘ logarithmicGraphBranch ζ) y d) 0 d| ≤ α) :
    ‖fderiv ℝ (gradientResetLogGrad u) ζ I‖ ≤ α := by
  have hE := Real.exp_pos ζ.re
  have h := gradient_reset_app_angular_of_branch_hessian (M := α / Real.exp ζ.re) hu
    (fun d hd => (le_div_iff₀' hE).mpr (hess d hd))
  rwa [div_mul_cancel₀ _ hE.ne'] at h

/-- **Study §4.2 (a)**: on a smooth minimal log-graph with `|v(ζ)| ≤ 1/2`,
`|∂_θ v(ζ)| ≤ 7 ρ √(-K)` with `ρ = e^{Re ζ}` (`√(-K) = |A|/√2`). -/
theorem gradient_reset_app_angular_of_curvature {u : ℂ → ℝ} {ζ : ℂ}
    (smooth : ∀ z ∈ ball ζ 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball ζ 1, coordinateMeanCurvature (logarithmicGraph u) z = 0)
    (slope : ‖gradientResetLogGrad u ζ‖ ≤ 1 / 2) :
    ‖fderiv ℝ (gradientResetLogGrad u) ζ I‖ ≤
      7 * (Real.exp ζ.re * chartCurvatureScale (logarithmicGraph u) ζ) := by
  have data := logarithmic_minimal_graph_cartesian_branch smooth minimal
  have rp : 0 < ‖exp ζ‖ / 2 := by
    have := norm_pos_iff.mpr (exp_ne_zero ζ)
    positivity
  have h0 := data 0 (mem_ball_self rp)
  have hu : ContDiffAt ℝ 2 u ζ := (smooth ζ (mem_ball_self one_pos)).of_le (by norm_num)
  have hU : ContDiffAt ℝ 2 (u ∘ logarithmicGraphBranch ζ) 0 :=
    gradient_reset_app_branch_contDiffAt hu
  have hgrad : gradientResetLogGrad u ζ =
      gradientResetCartGrad (u ∘ logarithmicGraphBranch ζ) 0 := by
    have h := gradient_reset_app_logGrad_eq (gradient_reset_app_branch_rep u ζ)
      (by rw [sub_self]; exact hU.differentiableAt (by norm_num))
    rwa [sub_self] at h
  have small : graphSlope (u ∘ logarithmicGraphBranch ζ) 1 0 ^ 2 +
      graphSlope (u ∘ logarithmicGraphBranch ζ) I 0 ^ 2 ≤ 1 / 4 := by
    have hn := gradient_reset_app_cartGrad_norm_sq (u ∘ logarithmicGraphBranch ζ) 0
    rw [← hgrad] at hn
    have hs := norm_nonneg (gradientResetLogGrad u ζ)
    have hfd : fderiv ℝ (u ∘ logarithmicGraphBranch ζ) 0 1 ^ 2 +
        fderiv ℝ (u ∘ logarithmicGraphBranch ζ) 0 I ^ 2 ≤ 1 / 4 := by
      rw [← hn]; nlinarith
    exact hfd
  have hess : ∀ d : ℂ, ‖d‖ ≤ 1 →
      |fderiv ℝ (fun y => fderiv ℝ (u ∘ logarithmicGraphBranch ζ) y d) 0 d| ≤
        7 * chartCurvatureScale (logarithmicGraph u) ζ := by
    intro d hd
    rw [← logarithmic_graph_branch_curvature smooth minimal]
    exact minimal_graph_second_derivative_le_curvature hU h0.2.1 small hd
  calc ‖fderiv ℝ (gradientResetLogGrad u) ζ I‖
      ≤ 7 * chartCurvatureScale (logarithmicGraph u) ζ * Real.exp ζ.re :=
        gradient_reset_app_angular_of_branch_hessian hu hess
    _ = 7 * (Real.exp ζ.re * chartCurvatureScale (logarithmicGraph u) ζ) := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_app_logGrad_eq
#print axioms TwoAxisHelicoid.gradient_reset_app_angular_eq
#print axioms TwoAxisHelicoid.gradient_reset_app_bilinear_bound
#print axioms TwoAxisHelicoid.gradient_reset_app_cartGrad_fderiv_norm_le
#print axioms TwoAxisHelicoid.gradient_reset_app_angular_of_hessian
#print axioms TwoAxisHelicoid.gradient_reset_app_angular_of_branch_hessian
#print axioms TwoAxisHelicoid.gradient_reset_app_angular_of_rho_hessian
#print axioms TwoAxisHelicoid.gradient_reset_app_angular_of_curvature
