import TwoAxisHelicoid.PaperLiftLogDiskToParameter

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology Function Complex
open scoped Topology

theorem controlled_log_disk_uniform_tilt (n:ℕ)(P:E3→L[ℝ]ℂ)(T:E3→ℝ)(y:E3){K:ℝ}(kp:0 < K)
    (low:(2*Real.exp 1)^n*T y < (2*K)⁻¹*‖P y‖)(np:∀v,‖P v‖≤‖v‖)
    (F:closedBall (0:ℂ) (n:ℝ)→E3)(gr:∀z,P (F z)=Complex.exp z*P y ∧ T (F z)≤2^n*T y):
    ∀z,2*K*T (F z)≤‖F z‖:=by
  intro z
  have h2:0 < 2*K:=by positivity
  have rz:-(n:ℝ)≤(z:ℂ).re:=by
    have n0:=mem_closedBall_zero_iff.mp z.2
    linarith [abs_re_le_norm (z:ℂ),neg_abs_le (z:ℂ).re]
  have e: 2*K*((2*Real.exp 1)^n*T y) < ‖P y‖:=by
    simpa only [←mul_assoc,mul_inv_cancel₀ h2.ne',one_mul] using mul_lt_mul_of_pos_left low h2
  have id:(Real.exp 1)^n=Real.exp (n:ℝ):=by rw [←Real.exp_nat_mul,mul_one]
  rw [mul_pow,id] at e
  have bd:2*K*(2^n*T y)≤Real.exp (-(n:ℝ))*‖P y‖:=by
    rw [Real.exp_neg,inv_mul_eq_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith
  calc
    _ ≤ 2*K*(2^n*T y):=mul_le_mul_of_nonneg_left (gr z).2 h2.le
    _ ≤ Real.exp (-(n:ℝ))*‖P y‖:=bd
    _ ≤ ‖P (F z)‖:=by
      rw [(gr z).1,norm_mul,Complex.norm_exp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr rz) (norm_nonneg _)
    _ ≤ _:=np _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.controlled_log_disk_uniform_tilt
