import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Composition of a barrier coordinate with a one-variable profile, and the
quadratic ball function.

If `g` is `C²` at `x` with `Dg(x) ≠ 0` and nonpositive Hessian trace on
conformal pairs killed by `Dg(x)`, and `φ` is smooth with `φ'(g x) > 0`,
then `φ ∘ g` has the same two properties. The ball function
`(R² - ‖y - x₀‖²)/(2R)` has derivative `-(1/R)⟪y - x₀, ·⟫` and Hessian
`-(1/R)‖w‖²`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

theorem tube_comp_fderiv_eventually {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {g : 𝔼 → ℝ} {x : 𝔼}
    (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fun y => φ (g y))=ᶠ[𝓝 x] fun y => deriv φ (g y)•fderiv ℝ g y := by
  have near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y h => h.differentiableAt (by norm_num)
  filter_upwards [near] with y hy
  exact ((hφ.differentiable (by simp) (g y)).hasDerivAt.comp_hasFDerivAt y hy.hasFDerivAt).fderiv

theorem tube_comp_second {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {g : 𝔼 → ℝ} {x : 𝔼}
    (hg : ContDiffAt ℝ 2 g x) (w : 𝔼) :
    fderiv ℝ (fderiv ℝ (fun y => φ (g y))) x w w=
      deriv (deriv φ) (g x)*(fderiv ℝ g x w*fderiv ℝ g x w)+
        deriv φ (g x)*fderiv ℝ (fderiv ℝ g) x w w := by
  rw [(tube_comp_fderiv_eventually hφ hg).fderiv_eq]
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have dφ' : HasDerivAt (deriv φ) (deriv (deriv φ) (g x)) (g x) :=
    (hd.differentiable (by simp) (g x)).hasDerivAt
  have dg : HasFDerivAt g (fderiv ℝ g x) x := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have c : HasFDerivAt (fun y => deriv φ (g y)) (deriv (deriv φ) (g x)•fderiv ℝ g x) x :=
    dφ'.comp_hasFDerivAt x dg
  have F : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have prod : HasFDerivAt (fun y => deriv φ (g y)•fderiv ℝ g y)
      (deriv φ (g x)•fderiv ℝ (fderiv ℝ g) x+
        (deriv (deriv φ) (g x)•fderiv ℝ g x).smulRight (fderiv ℝ g x)) x := c.smul F
  rw [prod.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

/-- Profiles with positive slope preserve the barrier conditions. -/
theorem tube_comp_barrier {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {g : 𝔼 → ℝ} {x : 𝔼}
    (hg : ContDiffAt ℝ 2 g x) (grad : fderiv ℝ g x≠0) (pos : 0<deriv φ (g x))
    (trace : ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → fderiv ℝ g x w₁=0 → fderiv ℝ g x w₂=0 →
      fderiv ℝ (fderiv ℝ g) x w₁ w₁+fderiv ℝ (fderiv ℝ g) x w₂ w₂≤0) :
    fderiv ℝ (fun y => φ (g y)) x≠0 ∧
      ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ → fderiv ℝ (fun y => φ (g y)) x w₁=0 →
        fderiv ℝ (fun y => φ (g y)) x w₂=0 →
          fderiv ℝ (fderiv ℝ (fun y => φ (g y))) x w₁ w₁+
            fderiv ℝ (fderiv ℝ (fun y => φ (g y))) x w₂ w₂≤0 := by
  have first := (tube_comp_fderiv_eventually hφ hg).self_of_nhds
  refine ⟨?_,?_⟩
  · rw [first]
    intro h
    exact grad ((smul_eq_zero.mp h).resolve_left pos.ne')
  · intro w₁ w₂ o q h₁ h₂
    have k (w : 𝔼) (hw : fderiv ℝ (fun y => φ (g y)) x w=0) : fderiv ℝ g x w=0 := by
      rw [first] at hw
      change deriv φ (g x)*fderiv ℝ g x w=0 at hw
      exact (mul_eq_zero.mp hw).resolve_left pos.ne'
    rw [tube_comp_second hφ hg w₁,tube_comp_second hφ hg w₂,k w₁ h₁,k w₂ h₂]
    have h := mul_nonpos_of_nonneg_of_nonpos pos.le (trace w₁ w₂ o q (k w₁ h₁) (k w₂ h₂))
    rw [mul_add] at h
    linarith

/-- The quadratic ball function and its derivative. -/
theorem tube_ball_function_hasFDerivAt (x₀ : 𝔼) (R : ℝ) (y : 𝔼) :
    HasFDerivAt (fun y => (R^2-‖y-x₀‖^2)/(2*R)) ((-(1/R))•innerSL ℝ (y-x₀)) y := by
  have h1 : HasFDerivAt (fun y : 𝔼 => ‖y-x₀‖^2)
      (2•(innerSL ℝ (y-x₀)).comp (ContinuousLinearMap.id ℝ 𝔼)) y :=
    ((hasFDerivAt_id y).sub_const x₀).norm_sq
  have h2 := (h1.const_sub (R^2)).const_mul (1/(2*R))
  have eq : (fun y : 𝔼 => (R^2-‖y-x₀‖^2)/(2*R))=fun y => 1/(2*R)*(R^2-‖y-x₀‖^2) := by
    funext y
    ring
  rw [eq]
  convert h2 using 1
  ext w
  simp
  ring

theorem tube_ball_function_fderiv (x₀ : 𝔼) (R : ℝ) :
    fderiv ℝ (fun y => (R^2-‖y-x₀‖^2)/(2*R))=fun y => (-(1/R))•innerSL ℝ (y-x₀) := by
  funext y
  exact (tube_ball_function_hasFDerivAt x₀ R y).fderiv

theorem tube_ball_function_second (x₀ : 𝔼) (R : ℝ) (y w : 𝔼) :
    fderiv ℝ (fderiv ℝ (fun y => (R^2-‖y-x₀‖^2)/(2*R))) y w w=-(1/R)*‖w‖^2 := by
  rw [tube_ball_function_fderiv]
  have h : HasFDerivAt (fun y : 𝔼 => (-(1/R))•innerSL ℝ (y-x₀))
      ((-(1/R))•(innerSL ℝ : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ).comp (ContinuousLinearMap.id ℝ 𝔼)) y :=
    ((innerSL ℝ : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const x₀)).const_smul (-(1/R))
  rw [h.fderiv]
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    innerSL_apply_apply,smul_eq_mul,real_inner_self_eq_norm_sq]

theorem tube_ball_function_contDiff (x₀ : 𝔼) (R : ℝ) :
    ContDiff ℝ ∞ (fun y : 𝔼 => (R^2-‖y-x₀‖^2)/(2*R)) :=
  ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_comp_barrier
#print axioms TwoAxisHelicoid.tube_ball_function_second
#print axioms TwoAxisHelicoid.tube_ball_function_contDiff
