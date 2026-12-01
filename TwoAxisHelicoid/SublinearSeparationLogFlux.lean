import TwoAxisHelicoid.MinimalGraphDivergenceDifference
import TwoAxisHelicoid.SublinearGraphCutoff

/-!
# The minimal surface equation in log-polar coordinates, in divergence form

A multivalued graph over an annulus is written in log-polar coordinates as
`logarithmicGraph u`, `z = log ρ + iθ ↦ (e^z, u z)`. The Cartesian slopes of
the graph are `e^{-Re z} ∇_z u` (rotated by `θ`), so its area weight is
`W = √(1 + e^{-2 Re z} |∇_z u|²)` (`sublinearSepLogWeight`) and its area flux
in the `z`-plane is `∇_z u / W` (`sublinearSepLogFluxX`, `sublinearSepLogFluxY`).

By conformal invariance of the Dirichlet form in two dimensions the minimal
surface equation is again `div_z (∇_z u / W) = 0` (`SublinearSepLogMinimal`).
`sublinear_sep_log_minimal_of_mean_curvature` derives it from the vanishing of
the mean curvature of the actual spatial map `logarithmicGraph u` on the unit
disk around the point: there the graph is the Cartesian minimal graph
`v = u ∘ logarithmicGraphBranch a` (`logarithmic_minimal_graph_cartesian_branch`),
`u = v ∘ (e^z - e^a)` near `a`, the log-polar flux is the Cartesian flux rotated
by `e^z`, and its divergence is `|e^a|²` times the Cartesian divergence, which
vanishes (`minimalGraphFlux_divergence_zero`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix

/-- The area weight `√(1 + e^{-2 Re z} |∇_z u|²)` of the logarithmic graph. -/
def sublinearSepLogWeight (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  graphAreaWeight (Real.exp (-z.re) * fderiv ℝ u z 1) (Real.exp (-z.re) * fderiv ℝ u z I)

/-- First component `∂ₓu / W` of the log-polar area flux. -/
def sublinearSepLogFluxX (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ u z 1 / sublinearSepLogWeight u z

/-- Second component `∂ᵧu / W` of the log-polar area flux. -/
def sublinearSepLogFluxY (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ u z I / sublinearSepLogWeight u z

/-- The log-polar minimal graph equation in divergence form,
`div_z (∇_z u / W) = 0`. -/
def SublinearSepLogMinimal (u : ℂ → ℝ) (z : ℂ) : Prop :=
  fderiv ℝ (sublinearSepLogFluxX u) z 1 + fderiv ℝ (sublinearSepLogFluxY u) z I = 0

/-- The real derivative of `exp`: `k ↦ k e^z`. -/
def sublinearSepExpDeriv (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight (exp z)).restrictScalars ℝ

theorem sublinear_sep_expDeriv_apply (z k : ℂ) : sublinearSepExpDeriv z k = k * exp z := by
  simp [sublinearSepExpDeriv]

theorem sublinear_sep_exp_hasFDerivAt (z : ℂ) :
    HasFDerivAt (fun y : ℂ => exp y) (sublinearSepExpDeriv z) z :=
  (hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ

theorem sublinear_sep_exp_neg_sq (x : ℝ) : Real.exp (-x) ^ 2 * Real.exp (2 * x) = 1 := by
  rw [sq, ← Real.exp_add, ← Real.exp_add, show -x + -x + 2 * x = 0 by ring, Real.exp_zero]

/-- A real-linear map on `ℂ` evaluated at `e^z` and `I e^z`. -/
theorem sublinear_sep_rotate_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L (exp z) = (exp z).re * L 1 + (exp z).im * L I ∧
      L (I * exp z) = -(exp z).im * L 1 + (exp z).re * L I := by
  constructor
  · rw [real_linear_complex_expansion L (exp z), smul_eq_mul, smul_eq_mul]
  · rw [real_linear_complex_expansion L (I * exp z), smul_eq_mul, smul_eq_mul, I_mul_re,
      I_mul_im]

/-- The area weight is invariant under the rotation by `e^z`. -/
theorem sublinear_sep_weight_rotate (z : ℂ) (p q : ℝ) :
    graphAreaWeight (Real.exp (-z.re) * ((exp z).re * p + (exp z).im * q))
        (Real.exp (-z.re) * (-(exp z).im * p + (exp z).re * q)) = graphAreaWeight p q := by
  unfold graphAreaWeight
  congr 1
  have hc := complex_exp_norm_sq z
  have he := sublinear_sep_exp_neg_sq z.re
  linear_combination (Real.exp (-z.re) ^ 2 * (p ^ 2 + q ^ 2)) * hc + (p ^ 2 + q ^ 2) * he

/-- **Rotation of the flux.** If `u = v ∘ g` near `z`, where `g` has real
derivative `k ↦ k e^z` at `z` and `v` is differentiable at `g z`, then the
log-polar flux of `u` at `z` is the Cartesian area flux of `v` at `g z` rotated
by `e^z`. -/
theorem sublinear_sep_flux_rotate {u v : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (germ : u =ᶠ[𝓝 z] fun y => v (g y)) (hg : HasFDerivAt g (sublinearSepExpDeriv z) z)
    (hv : DifferentiableAt ℝ v (g z)) :
    sublinearSepLogFluxX u z = (exp z).re * minimalGraphFluxX v (g z) +
        (exp z).im * minimalGraphFluxY v (g z) ∧
      sublinearSepLogFluxY u z = -(exp z).im * minimalGraphFluxX v (g z) +
        (exp z).re * minimalGraphFluxY v (g z) := by
  have hd : fderiv ℝ u z = (fderiv ℝ v (g z)).comp (sublinearSepExpDeriv z) :=
    germ.fderiv_eq.trans (hv.hasFDerivAt.comp z hg).fderiv
  have h1 : fderiv ℝ u z 1 =
      (exp z).re * fderiv ℝ v (g z) 1 + (exp z).im * fderiv ℝ v (g z) I := by
    rw [hd, ContinuousLinearMap.comp_apply, sublinear_sep_expDeriv_apply, one_mul]
    exact (sublinear_sep_rotate_apply _ z).1
  have hI : fderiv ℝ u z I =
      -(exp z).im * fderiv ℝ v (g z) 1 + (exp z).re * fderiv ℝ v (g z) I := by
    rw [hd, ContinuousLinearMap.comp_apply, sublinear_sep_expDeriv_apply]
    exact (sublinear_sep_rotate_apply _ z).2
  have hW : sublinearSepLogWeight u z =
      graphAreaWeight (fderiv ℝ v (g z) 1) (fderiv ℝ v (g z) I) := by
    unfold sublinearSepLogWeight
    rw [h1, hI]
    exact sublinear_sep_weight_rotate z _ _
  unfold sublinearSepLogFluxX sublinearSepLogFluxY minimalGraphFluxX minimalGraphFluxY
  rw [hW, h1, hI]
  constructor <;> ring

/-- **The log-polar divergence from the Cartesian one.** If near `a` the
function `u` is `v (e^z - e^a)` for a Cartesian minimal graph `v` around `0`,
then `u` solves the log-polar minimal graph equation at `a`: its log-polar
flux divergence is `|e^a|²` times the Cartesian flux divergence of `v` at `0`. -/
theorem sublinear_sep_log_minimal_of_cartesian {u v : ℂ → ℝ} {a : ℂ} {V : Set ℂ}
    (hV : V ∈ 𝓝 a) (agree : ∀ z ∈ V, u =ᶠ[𝓝 z] fun y => v (exp y - exp a))
    (hv : ∀ z ∈ V, DifferentiableAt ℝ v (exp z - exp a))
    (smooth0 : ContDiffAt ℝ 2 v 0) (minimal0 : MinimalGraphEquation v 0) :
    SublinearSepLogMinimal u a := by
  have hg : ∀ z, HasFDerivAt (fun y : ℂ => exp y - exp a) (sublinearSepExpDeriv z) z :=
    fun z => (sublinear_sep_exp_hasFDerivAt z).sub_const (exp a)
  have ga : exp a - exp a = 0 := sub_self _
  have rot : ∀ z ∈ V, _ := fun z hz =>
    sublinear_sep_flux_rotate (g := fun y : ℂ => exp y - exp a) (agree z hz) (hg z) (hv z hz)
  have eqX : sublinearSepLogFluxX u =ᶠ[𝓝 a] fun z =>
      (exp z).re * minimalGraphFluxX v (exp z - exp a) +
        (exp z).im * minimalGraphFluxY v (exp z - exp a) := by
    filter_upwards [hV] with z hz using (rot z hz).1
  have eqY : sublinearSepLogFluxY u =ᶠ[𝓝 a] fun z =>
      -(exp z).im * minimalGraphFluxX v (exp z - exp a) +
        (exp z).re * minimalGraphFluxY v (exp z - exp a) := by
    filter_upwards [hV] with z hz using (rot z hz).2
  obtain ⟨hX, hY⟩ := minimalGraphFlux_contDiffAt smooth0
  have dX : HasFDerivAt (minimalGraphFluxX v) (fderiv ℝ (minimalGraphFluxX v) 0)
      (exp a - exp a) := by
    rw [ga]
    exact (hX.differentiableAt one_ne_zero).hasFDerivAt
  have dY : HasFDerivAt (minimalGraphFluxY v) (fderiv ℝ (minimalGraphFluxY v) 0)
      (exp a - exp a) := by
    rw [ga]
    exact (hY.differentiableAt one_ne_zero).hasFDerivAt
  have cX0 := dX.comp a (hg a)
  have cY0 := dY.comp a (hg a)
  have cX : HasFDerivAt (fun z => minimalGraphFluxX v (exp z - exp a))
      ((fderiv ℝ (minimalGraphFluxX v) 0).comp (sublinearSepExpDeriv a)) a := cX0
  have cY : HasFDerivAt (fun z => minimalGraphFluxY v (exp z - exp a))
      ((fderiv ℝ (minimalGraphFluxY v) 0).comp (sublinearSepExpDeriv a)) a := cY0
  have re' : HasFDerivAt (fun z : ℂ => (exp z).re) (reCLM.comp (sublinearSepExpDeriv a)) a :=
    reCLM.hasFDerivAt.comp a (sublinear_sep_exp_hasFDerivAt a)
  have im' : HasFDerivAt (fun z : ℂ => (exp z).im) (imCLM.comp (sublinearSepExpDeriv a)) a :=
    imCLM.hasFDerivAt.comp a (sublinear_sep_exp_hasFDerivAt a)
  have DX := (re'.fun_mul cX).fun_add (im'.fun_mul cY)
  have DY := (im'.fun_neg.fun_mul cX).fun_add (re'.fun_mul cY)
  have div0 := minimalGraphFlux_divergence_zero smooth0 minimal0
  obtain ⟨rX1, rXI⟩ := sublinear_sep_rotate_apply (fderiv ℝ (minimalGraphFluxX v) 0) a
  obtain ⟨rY1, rYI⟩ := sublinear_sep_rotate_apply (fderiv ℝ (minimalGraphFluxY v) 0) a
  rw [SublinearSepLogMinimal, eqX.fderiv_eq, eqY.fderiv_eq, DX.fderiv, DY.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply,
    ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply, smul_eq_mul,
    sublinear_sep_expDeriv_apply, one_mul, I_mul_re, I_mul_im, rX1, rXI, rY1, rYI]
  linear_combination ((exp a).re ^ 2 + (exp a).im ^ 2) * div0

/-- The branch of the logarithm inverts `e^z - e^a` on the unit disk around `a`. -/
theorem sublinear_sep_branch_exp {a z : ℂ} (hz : z ∈ ball a 1) :
    logarithmicGraphBranch a (exp z - exp a) = z := by
  have hne := exp_ne_zero a
  have e1 : 1 + (exp z - exp a) / exp a = exp (z - a) := by
    rw [exp_sub]
    field_simp
    ring
  have hzim : |(z - a).im| < Real.pi := by
    have h1 := abs_im_le_norm (z - a)
    have h2 : ‖z - a‖ < 1 := by rw [← dist_eq_norm]; exact hz
    linarith [Real.pi_gt_three]
  rw [logarithmicGraphBranch, e1, log_exp (by linarith [neg_abs_le (z - a).im])
    (by linarith [le_abs_self (z - a).im])]
  ring

/-- **The log-polar minimal graph equation from the mean curvature.** If the
actual spatial map `logarithmicGraph u` is smooth with vanishing mean curvature
on the unit disk around `a`, then `u` solves `div_z (∇_z u / W) = 0` at `a`. -/
theorem sublinear_sep_log_minimal_of_mean_curvature {u : ℂ → ℝ} {a : ℂ}
    (smooth : ∀ z ∈ ball a 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a 1, coordinateMeanCurvature (logarithmicGraph u) z = 0) :
    SublinearSepLogMinimal u a := by
  have data := logarithmic_minimal_graph_cartesian_branch smooth minimal
  have rp : 0 < ‖exp a‖ / 2 := by
    have := norm_pos_iff.mpr (exp_ne_zero a)
    positivity
  let V : Set ℂ := ball a 1 ∩ (fun y : ℂ => exp y - exp a) ⁻¹' ball 0 (‖exp a‖ / 2)
  have openV : IsOpen V :=
    isOpen_ball.inter (isOpen_ball.preimage (continuous_exp.sub continuous_const))
  have aV : a ∈ V := ⟨mem_ball_self one_pos, by simp [rp]⟩
  refine sublinear_sep_log_minimal_of_cartesian (v := u ∘ logarithmicGraphBranch a)
    (openV.mem_nhds aV) (fun z hz => ?_) (fun z hz => ?_)
    ((data 0 (mem_ball_self rp)).1.of_le (by norm_num)) (data 0 (mem_ball_self rp)).2.1
  · filter_upwards [isOpen_ball.mem_nhds hz.1] with y hy
    simp only [Function.comp_apply, sublinear_sep_branch_exp hy]
  · exact (data _ hz.2).1.differentiableAt (by simp)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_flux_rotate
#print axioms TwoAxisHelicoid.sublinear_sep_log_minimal_of_cartesian
#print axioms TwoAxisHelicoid.sublinear_sep_log_minimal_of_mean_curvature
