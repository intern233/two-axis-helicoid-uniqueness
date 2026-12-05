import TwoAxisHelicoid.PositiveHarmonicDiskGradient
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ComplexConjugate
/-- For bounded holomorphic disk-valued functions, linear approach of
their modulus to one gives genuine uniform angular derivative control
on a logarithmic end collar. -/
theorem collar_derivative_of_linear_disk_defect {u:ℂ→ℂ}{A C:ℝ}
    (an:∀z:ℂ,0<z.re→z.re<A→AnalyticAt ℂ u z)
    (unit:∀z:ℂ,0<z.re→z.re<A→‖u z‖<1)
    (defect:∀z:ℂ,0<z.re→z.re<A→1-‖u z‖≤C*z.re)
    {z:ℂ}(zp:0<z.re)(za:z.re<A/2)(low:1/2≤‖u z‖):‖deriv u z‖≤32*C:=by
  let H(w:ℂ):=1-conj (u z)*u (z+w)
  have radius:0<z.re/2:=by positivity
  have inside(w:ℂ)(h:w∈ball (0:ℂ) (z.re/2)):0<(z+w).re ∧ (z+w).re<A:=by
    have n:=mem_ball_zero_iff.mp h
    rw [add_re]
    exact ⟨by linarith [abs_le.mp (abs_re_le_norm w)],by linarith [abs_le.mp (abs_re_le_norm w)]⟩
  have ah:AnalyticOnNhd ℂ H (ball 0 (z.re/2)):=by
    intro w hw
    exact analyticAt_const.sub (analyticAt_const.mul ((an _ (inside w hw).1 (inside w hw).2).comp
      (analyticAt_const.add analyticAt_id)))
  have zu:=unit z zp (by linarith)
  have center:(H 0).re=1-‖u z‖^2:=by
    simp only [H,add_zero,sub_re,one_re,mul_re,conj_re,conj_im,neg_mul,sub_neg_eq_add]
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have pos:0<(H 0).re:=by rw [center];nlinarith [norm_nonneg (u z),mul_self_lt_mul_self (norm_nonneg (u z)) zu]
  have nn(w:ℂ)(hw:w∈ball (0:ℂ) (z.re/2)):0≤(H w).re:=by
    have up:=unit (z+w) (inside w hw).1 (inside w hw).2
    have bound:‖conj (u z)*u (z+w)‖ < 1:=by
      rw [norm_mul,norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) up.le).trans_lt zu
    have est:=Complex.re_le_norm (conj (u z)*u (z+w))
    dsimp [H];linarith
  have h:=positive_real_part_disk_derivative radius ah pos nn
  have dj:HasDerivAt H (-conj (u z)*deriv u z) 0:=by
    have d:HasDerivAt (fun w:ℂ=>u (z+w)) (deriv u z) 0:=by
      simpa [Function.comp_def] using ((an z zp (by linarith)).differentiableAt.hasDerivAt.comp_of_eq (0:ℂ)
        ((hasDerivAt_const (0:ℂ) z).add (hasDerivAt_id (0:ℂ))) (by simp))
    convert (d.const_mul (conj (u z))).const_sub (1:ℂ) using 1; ring
  rw [dj.deriv,norm_mul,norm_neg,norm_conj,center] at h
  have cap:1-‖u z‖^2≤2*(C*z.re):=by
    nlinarith [defect z zp (by linarith),sq_nonneg (1-‖u z‖)]
  have h' :=(le_div_iff₀ radius).mp h
  have p:(1/2:ℝ)*‖deriv u z‖≤‖u z‖*‖deriv u z‖:=mul_le_mul_of_nonneg_right low (norm_nonneg _)
  have result:(‖deriv u z‖/4)*z.re≤8*C*z.re:=by
    nlinarith [mul_le_mul_of_nonneg_right p radius.le]
  have cut:‖deriv u z‖/4≤8*C:=le_of_mul_le_mul_right result zp
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.collar_derivative_of_linear_disk_defect
