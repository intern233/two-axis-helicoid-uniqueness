import TwoAxisHelicoid.GradientResetCartesian
import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.SublinearSeparationLogFlux

/-!
# Gradient reset, part 3: the Weierstrass data on the log-polar plane

Study: `audit/independent-annals-20261127/gradient-reset-study.md`, §3.1 "Transfer to the
ζ-plane" and §3.3 Step 0 (task key `grlean`).

A multivalued graph is `logarithmicGraph u : ζ ↦ (Re e^ζ, Im e^ζ, u ζ)`. Its Cartesian gradient
at the point `e^ζ` is `v = (u_s + i u_θ)/conj(e^ζ)` (`gradientResetLogGrad`, with
`gradientResetCartGrad u ζ = u_s + i u_θ`), its Gauss map is `g = gauss(v)`
(`gradientResetLogGauss`), and the Weierstrass form pulled back by `ζ ↦ e^ζ` is
`η_ζ(e) = F(g) conj(e e^ζ) + G(g) e e^ζ` (`gradientResetLogFormOf g`).

On every unit log-disk where `u` is smooth with vanishing mean curvature, the repo's Cartesian
branch `logarithmic_minimal_graph_cartesian_branch` writes the graph as a Cartesian minimal
graph `U_a = u ∘ logarithmicGraphBranch a`; `gradient_reset_logGrad_branch` identifies `v` with
the gradient of `U_a`, and Lemmas A and B (part 2) pull back by the chain rule:
* `gradient_reset_log_local_primitive`: a local `C²` primitive of `η` near every such point;
* `gradient_reset_log_local_wedge`: `Dg(e)·η(e') = Dg(e')·η(e)` there;
* `gradient_reset_log_primitive`: on a convex set `S` all of whose points carry such a disk,
  `η` has a primitive `h` (`HasFDerivWithinAt` on `S`, via Mathlib's Poincaré lemma);
* `gradient_reset_log_form_regular`: `η` is differentiable with symmetric derivative there.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric
open scoped ComplexConjugate Topology ContDiff

/-- The Cartesian gradient `v = (u_s + i u_θ)/conj(e^ζ)` of the log-parametrized graph. -/
def gradientResetLogGrad (u : ℂ → ℝ) (ζ : ℂ) : ℂ :=
  gradientResetCartGrad u ζ / conj (exp ζ)

/-- The stereographic Gauss map of the log-parametrized graph. -/
def gradientResetLogGauss (u : ℂ → ℝ) (ζ : ℂ) : ℂ :=
  gradientResetGauss (gradientResetLogGrad u ζ)

/-- The Weierstrass form pulled back to the log plane, for a Gauss field `g`:
`e ↦ F(g ζ) conj(e e^ζ) + G(g ζ) e e^ζ`. -/
def gradientResetLogFormOf (g : ℂ → ℂ) (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  (gradientResetForm (g ζ)).comp (sublinearSepExpDeriv ζ)

theorem gradientResetLogFormOf_apply (g : ℂ → ℂ) (ζ e : ℂ) :
    gradientResetLogFormOf g ζ e = gradientResetForm (g ζ) (e * exp ζ) := by
  show gradientResetForm (g ζ) (sublinearSepExpDeriv ζ e) = _
  rw [sublinear_sep_expDeriv_apply]

theorem gradient_reset_logGrad_contDiffAt {u : ℂ → ℝ} {ζ : ℂ} (hu : ContDiffAt ℝ 2 u ζ) :
    ContDiffAt ℝ 1 (gradientResetLogGrad u) ζ := by
  have hexp : ContDiffAt ℝ 1 (fun y : ℂ => conj (exp y)) ζ :=
    conjCLE.contDiff.contDiffAt.comp ζ (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt
  have hne : conj (exp ζ) ≠ 0 := (map_ne_zero _).mpr (exp_ne_zero ζ)
  have h := (gradient_reset_cartGrad_contDiffAt hu).mul (hexp.fun_inv hne)
  convert h using 1
  funext x
  rw [gradientResetLogGrad, div_eq_mul_inv]

/-- On the unit log-disk around `a`, the log gradient is the Cartesian gradient of the branch
`U_a = u ∘ logarithmicGraphBranch a` at the horizontal point `e^ζ - e^a`. -/
theorem gradient_reset_logGrad_branch {u : ℂ → ℝ} {a ζ : ℂ} (hζ : ζ ∈ ball a 1)
    (hdiff : DifferentiableAt ℝ (u ∘ logarithmicGraphBranch a) (exp ζ - exp a)) :
    gradientResetLogGrad u ζ =
      gradientResetCartGrad (u ∘ logarithmicGraphBranch a) (exp ζ - exp a) := by
  have germ : u =ᶠ[𝓝 ζ] fun y => (u ∘ logarithmicGraphBranch a) (exp y - exp a) := by
    filter_upwards [isOpen_ball.mem_nhds hζ] with y hy
    simp only [Function.comp_apply, sublinear_sep_branch_exp hy]
  have hg : HasFDerivAt (fun y : ℂ => exp y - exp a) (sublinearSepExpDeriv ζ) ζ :=
    (sublinear_sep_exp_hasFDerivAt ζ).sub_const (exp a)
  have hd : fderiv ℝ u ζ =
      (fderiv ℝ (u ∘ logarithmicGraphBranch a) (exp ζ - exp a)).comp (sublinearSepExpDeriv ζ) :=
    germ.fderiv_eq.trans (hdiff.hasFDerivAt.comp ζ hg).fderiv
  have h1 : fderiv ℝ u ζ 1 =
      (exp ζ).re * fderiv ℝ (u ∘ logarithmicGraphBranch a) (exp ζ - exp a) 1 +
        (exp ζ).im * fderiv ℝ (u ∘ logarithmicGraphBranch a) (exp ζ - exp a) I := by
    rw [hd, ContinuousLinearMap.comp_apply, sublinear_sep_expDeriv_apply, one_mul]
    exact (sublinear_sep_rotate_apply _ ζ).1
  have hI : fderiv ℝ u ζ I =
      -(exp ζ).im * fderiv ℝ (u ∘ logarithmicGraphBranch a) (exp ζ - exp a) 1 +
        (exp ζ).re * fderiv ℝ (u ∘ logarithmicGraphBranch a) (exp ζ - exp a) I := by
    rw [hd, ContinuousLinearMap.comp_apply, sublinear_sep_expDeriv_apply]
    exact (sublinear_sep_rotate_apply _ ζ).2
  have hne : conj (exp ζ) ≠ 0 := (map_ne_zero _).mpr (exp_ne_zero ζ)
  rw [gradientResetLogGrad, div_eq_iff hne]
  apply Complex.ext
  · simp only [gradientResetCartGrad, graphSlope, mul_re, conj_re, conj_im, h1]
    ring
  · simp only [gradientResetCartGrad, graphSlope, mul_im, conj_re, conj_im, hI]
    ring

/-- **Lemma A on the log plane**: near every point `a` whose unit log-disk carries a smooth
minimal graph, the pulled-back Weierstrass form has a local `C²` primitive. -/
theorem gradient_reset_log_local_primitive {u : ℂ → ℝ} {a : ℂ}
    (smooth : ∀ z ∈ ball a 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a 1, coordinateMeanCurvature (logarithmicGraph u) z = 0) :
    ∃ H : ℂ → ℂ, ContDiffAt ℝ 2 H a ∧
      ∀ᶠ ζ in 𝓝 a, HasFDerivAt H (gradientResetLogFormOf (gradientResetLogGauss u) ζ) ζ := by
  have data := logarithmic_minimal_graph_cartesian_branch smooth minimal
  have rp : 0 < ‖exp a‖ / 2 := by
    have := norm_pos_iff.mpr (exp_ne_zero a)
    positivity
  have hsm : ∀ w ∈ ball (0:ℂ) (‖exp a‖ / 2), ContDiffAt ℝ 2 (u ∘ logarithmicGraphBranch a) w :=
    fun w hw => (data w hw).1.of_le (by norm_num)
  have hmin : ∀ w ∈ ball (0:ℂ) (‖exp a‖ / 2),
      MinimalGraphEquation (u ∘ logarithmicGraphBranch a) w := fun w hw => (data w hw).2.1
  obtain ⟨H, hH⟩ := gradient_reset_cartesian_primitive isOpen_ball (convex_ball _ _) hsm hmin
  have openV : IsOpen (ball a 1 ∩ (fun y : ℂ => exp y - exp a) ⁻¹' ball 0 (‖exp a‖ / 2)) :=
    isOpen_ball.inter (isOpen_ball.preimage (continuous_exp.sub continuous_const))
  have aV : a ∈ ball a 1 ∩ (fun y : ℂ => exp y - exp a) ⁻¹' ball 0 (‖exp a‖ / 2) :=
    ⟨mem_ball_self one_pos, by simp [rp]⟩
  refine ⟨fun y => H (exp y - exp a), ?_, ?_⟩
  · have hHa : ContDiffAt ℝ 2 H (exp a - exp a) := by
      rw [sub_self]; exact (hH 0 (mem_ball_self rp)).2
    exact hHa.comp a (((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt).sub contDiffAt_const)
  · filter_upwards [openV.mem_nhds aV] with ζ hζ
    have hd := (hH _ hζ.2).1.comp ζ ((sublinear_sep_exp_hasFDerivAt ζ).sub_const (exp a))
    rw [gradientResetLogFormOf, gradientResetLogGauss,
      gradient_reset_logGrad_branch hζ.1 ((data _ hζ.2).1.differentiableAt (by simp))]
    exact hd

/-- **Lemma B on the log plane**: `Dg(e)·η(e') = Dg(e')·η(e)` at every point whose unit
log-disk carries a smooth minimal graph. -/
theorem gradient_reset_log_local_wedge {u : ℂ → ℝ} {a : ℂ}
    (smooth : ∀ z ∈ ball a 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a 1, coordinateMeanCurvature (logarithmicGraph u) z = 0) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (gradientResetLogGauss u) D a ∧
      ∀ e e', D e * gradientResetLogFormOf (gradientResetLogGauss u) a e' =
        D e' * gradientResetLogFormOf (gradientResetLogGauss u) a e := by
  have data := logarithmic_minimal_graph_cartesian_branch smooth minimal
  have rp : 0 < ‖exp a‖ / 2 := by
    have := norm_pos_iff.mpr (exp_ne_zero a)
    positivity
  have h0 : exp a - exp a = 0 := sub_self _
  have hU0 : ContDiffAt ℝ 2 (u ∘ logarithmicGraphBranch a) 0 :=
    (data 0 (mem_ball_self rp)).1.of_le (by norm_num)
  have hm0 : MinimalGraphEquation (u ∘ logarithmicGraphBranch a) 0 := (data 0 (mem_ball_self rp)).2.1
  have hgd : DifferentiableAt ℝ (gradientResetCartGauss (u ∘ logarithmicGraphBranch a))
      (exp a - exp a) := by
    rw [h0]; exact (gradient_reset_cartGauss_contDiffAt hU0).differentiableAt one_ne_zero
  have openV : IsOpen (ball a 1 ∩ (fun y : ℂ => exp y - exp a) ⁻¹' ball 0 (‖exp a‖ / 2)) :=
    isOpen_ball.inter (isOpen_ball.preimage (continuous_exp.sub continuous_const))
  have aV : a ∈ ball a 1 ∩ (fun y : ℂ => exp y - exp a) ⁻¹' ball 0 (‖exp a‖ / 2) :=
    ⟨mem_ball_self one_pos, by simp [rp]⟩
  have germ : gradientResetLogGauss u =ᶠ[𝓝 a]
      fun ζ => gradientResetCartGauss (u ∘ logarithmicGraphBranch a) (exp ζ - exp a) := by
    filter_upwards [openV.mem_nhds aV] with ζ hζ
    rw [gradientResetLogGauss, gradientResetCartGauss,
      gradient_reset_logGrad_branch hζ.1 ((data _ hζ.2).1.differentiableAt (by simp))]
  have hD := (hgd.hasFDerivAt.comp a
    ((sublinear_sep_exp_hasFDerivAt a).sub_const (exp a))).congr_of_eventuallyEq germ
  refine ⟨_, hD, fun e e' => ?_⟩
  have hη : gradientResetLogFormOf (gradientResetLogGauss u) a =
      (gradientResetCartForm (u ∘ logarithmicGraphBranch a) (exp a - exp a)).comp
        (sublinearSepExpDeriv a) := by
    rw [gradientResetLogFormOf, gradientResetCartForm, gradientResetCartGauss,
      gradientResetLogGauss, gradient_reset_logGrad_branch (mem_ball_self one_pos)
        ((data (exp a - exp a) (by simp [rp])).1.differentiableAt (by simp))]
  have hw := gradient_reset_cartesian_wedge hU0 hm0 (sublinearSepExpDeriv a e)
    (sublinearSepExpDeriv a e')
  rw [hη]
  simp only [ContinuousLinearMap.comp_apply]
  rw [h0]
  exact hw

/-- A local `C²` primitive makes a form differentiable, with symmetric derivative. -/
theorem gradient_reset_form_regular {form : ℂ → ℂ →L[ℝ] ℂ} {H : ℂ → ℂ} {a : ℂ}
    (hH : ContDiffAt ℝ 2 H a) (der : ∀ᶠ w in 𝓝 a, HasFDerivAt H (form w) w) :
    HasFDerivAt form (fderiv ℝ (fderiv ℝ H) a) a ∧
      ∀ v w, fderiv ℝ (fderiv ℝ H) a v w = fderiv ℝ (fderiv ℝ H) a w v := by
  have eqn : form =ᶠ[𝓝 a] fderiv ℝ H := der.mono fun _ h => h.fderiv.symm
  have hd : DifferentiableAt ℝ (fderiv ℝ H) a :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ⟨hd.hasFDerivAt.congr_of_eventuallyEq eqn,
    fun v w => (hH.isSymmSndFDerivAt (by norm_num)).eq v w⟩

/-- The pulled-back Weierstrass form is differentiable with symmetric derivative at every point
whose unit log-disk carries a smooth minimal graph (`d η = 0`). -/
theorem gradient_reset_log_form_regular {u : ℂ → ℝ} {a : ℂ}
    (smooth : ∀ z ∈ ball a 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a 1, coordinateMeanCurvature (logarithmicGraph u) z = 0) :
    ∃ D : ℂ →L[ℝ] ℂ →L[ℝ] ℂ,
      HasFDerivAt (gradientResetLogFormOf (gradientResetLogGauss u)) D a ∧
        ∀ v w, D v w = D w v := by
  obtain ⟨H, hH, der⟩ := gradient_reset_log_local_primitive smooth minimal
  exact ⟨_, gradient_reset_form_regular hH der⟩

/-- **Step 0** (primitive `h` with `dh = η`): on a convex set `S` each of whose points has its
unit log-disk inside a region where `u` is smooth with vanishing mean curvature. -/
theorem gradient_reset_log_primitive {u : ℂ → ℝ} {U S : Set ℂ} (hS : Convex ℝ S)
    (hU : ∀ ζ ∈ S, ball ζ 1 ⊆ U) (smooth : ∀ ζ ∈ U, ContDiffAt ℝ ∞ u ζ)
    (minimal : ∀ ζ ∈ U, coordinateMeanCurvature (logarithmicGraph u) ζ = 0) :
    ∃ h : ℂ → ℂ, ∀ ζ ∈ S,
      HasFDerivWithinAt h (gradientResetLogFormOf (gradientResetLogGauss u) ζ) S ζ := by
  have loc : ∀ ζ ∈ S, ∃ D : ℂ →L[ℝ] ℂ →L[ℝ] ℂ,
      HasFDerivAt (gradientResetLogFormOf (gradientResetLogGauss u)) D ζ ∧
        ∀ v w, D v w = D w v := fun ζ hζ =>
    gradient_reset_log_form_regular (fun z hz => smooth z (hU ζ hζ hz))
      (fun z hz => minimal z (hU ζ hζ hz))
  choose! D hD using loc
  exact hS.exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric (dω := D)
    (fun ζ hζ => (hD ζ hζ).1.hasFDerivWithinAt) (fun ζ hζ v _ w _ => (hD ζ hζ).2 v w)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_logGrad_branch
#print axioms TwoAxisHelicoid.gradient_reset_log_local_primitive
#print axioms TwoAxisHelicoid.gradient_reset_log_local_wedge
#print axioms TwoAxisHelicoid.gradient_reset_log_form_regular
#print axioms TwoAxisHelicoid.gradient_reset_log_primitive
