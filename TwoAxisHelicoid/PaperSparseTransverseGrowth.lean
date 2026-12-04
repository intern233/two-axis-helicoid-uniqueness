import TwoAxisHelicoid.PaperSparseCirclePoleTest

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Metric Topology

/-- A sparse bound on a single real component of a holomorphic potential
controls a second logarithmic potential when the physical horizontal
derivative bounds its exponential. -/
theorem meromorphic_log_derivative_of_sparse_transverse_growth {H J : ℂ → ℂ} {R : ℝ}
    (hR : 0<R) (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ H z ∧ AnalyticAt ℂ J z)
    (comparison : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → Real.exp |(J z).re| ≤ 1+2*‖deriv H z‖)
    (N : ℕ) {C : ℝ} (hC : 0<C)
    (test : ∀ ε : ℝ, 0<ε → ∃ r : ℝ, 0<r ∧ r<ε ∧
      ∀ z : ℂ, ‖z‖=r → |(H z).re| ≤ Real.exp (C/r^N)) :
    MeromorphicAt (deriv J) 0 := by
  obtain ⟨b,bp,bR,outer⟩ := test R hR
  let D := (2:ℝ)^(N+1)*(C+16)
  have dp : 0<D := by dsimp [D]; positivity
  apply meromorphic_derivative_of_sparse_circle_real_bounds hR (fun z p s => (hol z p s).2) (N+1) dp
  intro ε ep
  obtain ⟨r,rp,small,inner⟩ := test (min 1 (min (ε/2) (b/4))) (lt_min zero_lt_one (lt_min (half_pos ep) (by positivity)))
  have r1 : r<1 := small.trans_le (min_le_left _ _)
  have rε : r<ε/2 := small.trans_le ((min_le_left _ _).trans' (min_le_right _ _))
  have rb : r<b/4 := small.trans_le ((min_le_right _ _).trans' (min_le_right _ _))
  refine ⟨2*r,by positivity,by linarith,?_⟩
  intro z nz
  have whole (w : ℂ) (hw : w∈ball z r) : r ≤ ‖w‖ ∧ ‖w‖ ≤ b := by
    have cl : ‖w-z‖<r := by simpa [mem_ball,dist_eq_norm] using hw
    have up := norm_add_le (w-z) z
    have low := norm_add_le (z-w) w
    rw [sub_add_cancel] at up low
    rw [norm_sub_rev z w] at low
    constructor <;> linarith
  let T := C/r^N
  have tp : 0 ≤ T := (div_pos hC (pow_pos rp _)).le
  have bound (w : ℂ) (hw : w∈ball z r) : |(H w).re| ≤ Real.exp T := by
    apply annular_abs_real_le_from_two_circles (fun u l v => (hol u (rp.trans_le l) (v.trans_lt bR)).1.differentiableAt)
      _ (whole w hw).1 (whole w hw).2
    intro v hv
    rcases hv with eq|eq
    · exact inner v eq
    · apply (outer v eq).trans (Real.exp_le_exp.mpr ?_)
      exact div_le_div_of_nonneg_left hC.le (pow_pos rp N) (pow_le_pow_left₀ rp.le (by linarith) N)
  have grad := derivative_bound_of_bounded_real_part rp (Real.exp_pos T)
    (fun w hw => (hol w (rp.trans_le (whole w hw).1) ((whole w hw).2.trans_lt bR)).1.differentiableAt.differentiableWithinAt) bound
  have estimate := comparison z (by rw [nz]; positivity) (by linarith)
  have one : 1 ≤ Real.exp T := Real.one_le_exp tp
  have logbound : |(J z).re| ≤ T+16/r := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_add]
    calc
      _ ≤ 1+2*‖deriv H z‖ := estimate
      _ ≤ Real.exp T + 2*(8*Real.exp T/r) := by linarith
      _ = Real.exp T*(16/r+1) := by ring
      _ ≤ Real.exp T*Real.exp (16/r) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos T).le
  apply logbound.trans
  dsimp [T,D]
  rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (2:ℝ)≠0))]
  apply (le_div_iff₀ (pow_pos rp _)).mpr
  rw [pow_succ]
  have hn : r^N ≤ 1 := pow_le_one₀ rp.le r1.le
  calc
    _ = C*r+16*r^N := by field_simp
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left r1.le hC.le]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphic_log_derivative_of_sparse_transverse_growth
