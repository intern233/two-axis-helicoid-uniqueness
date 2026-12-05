import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric MeasureTheory ContinuousLinearMap
open scoped Convolution Topology ContDiff NNReal

/-- If a scalar field is Lipschitz on a coordinate ball then its normalized
positive mollification has exactly the same Lipschitz constant on the smaller
ball where every translating kernel stays inside the original one. -/
theorem a_positive_compactly_supported_mollifier_preserves_the_local_lipschitz_constant_on_each_interior_ball
    (φ : ContDiffBump (0:ℂ)) {f : ℂ → ℝ} (cf : Continuous f)
    {p : ℂ} {s : ℝ} {K : ℝ≥0} (bound : LipschitzOnWith K f (ball p s)) :
    LipschitzOnWith K (φ.normed volume ⋆[lsmul ℝ ℝ,volume] f) (ball p (s - φ.rOut)) := by
  let w := φ.normed volume
  have wi : Integrable w := φ.integrable_normed
  have wg := (φ.hasCompactSupport_normed (μ:=volume)).convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
    ((φ.contDiff_normed (μ:=volume) (n:=⊤)).continuous.locallyIntegrable (μ:=volume)) cf
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  let A (z t:ℂ) := w t * f (z-t)
  have ia (z:ℂ) : Integrable (A z) := wg z
  have conv (z:ℂ) : (φ.normed volume ⋆[lsmul ℝ ℝ,volume] f) z = ∫ t, A z t := rfl
  have each (t:ℂ) : ‖A x t - A y t‖ ≤ w t * (K * dist x y) := by
    by_cases zero : w t = 0
    · simp only [A,zero,zero_mul,sub_self,norm_zero,le_refl]
    have small : ‖t‖ < φ.rOut := by
      change t ∈ support (φ.normed volume) at zero
      rw [φ.support_normed_eq,mem_ball_zero_iff] at zero
      exact zero
    have sub {z:ℂ} (hz:z∈ball p (s-φ.rOut)) : z-t∈ball p s := by
      have tri := dist_triangle (z-t) z p
      have step : dist (z-t) z = ‖t‖ := by simp
      rw [step] at tri
      exact mem_ball.mpr (by linarith [mem_ball.mp hz])
    have diff := bound.dist_le_mul (x-t) (sub hx) (y-t) (sub hy)
    have tr : dist (x-t) (y-t) = dist x y := by
      simp only [dist_eq_norm]
      rw [show x-t-(y-t)=x-y by abel]
    rw [tr] at diff
    change ‖w t * f (x-t) - w t * f (y-t)‖ ≤ _
    rw [←mul_sub,norm_mul,Real.norm_of_nonneg (φ.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left diff (φ.nonneg_normed t)
  rw [conv,conv,dist_eq_norm,←integral_sub (ia x) (ia y)]
  calc
    _ ≤ ∫ t, ‖A x t - A y t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, w t * (K * dist x y) := integral_mono ((ia x).sub (ia y)).norm (wi.mul_const _) each
    _ = _ := by rw [integral_mul_const];change (∫ t,φ.normed volume t)*_=_;rw [φ.integral_normed,one_mul]

/-- The smooth gradient of a mollified field respects every Lipschitz bound on
a ball larger than the radius of its smoothing kernel. -/
theorem the_frechet_derivative_of_a_mollified_scalar_field_respects_its_available_local_lipschitz_bound
    (φ : ContDiffBump (0:ℂ)) {f : ℂ → ℝ} (cf : Continuous f) {p : ℂ} {s : ℝ}
    (inside : φ.rOut < s) {K : ℝ≥0} (bound : LipschitzOnWith K f (ball p s)) :
    ‖fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ,volume] f) p‖ ≤ K := by
  exact norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds p (sub_pos.mpr inside))
    (a_positive_compactly_supported_mollifier_preserves_the_local_lipschitz_constant_on_each_interior_ball φ cf bound)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_frechet_derivative_of_a_mollified_scalar_field_respects_its_available_local_lipschitz_bound
