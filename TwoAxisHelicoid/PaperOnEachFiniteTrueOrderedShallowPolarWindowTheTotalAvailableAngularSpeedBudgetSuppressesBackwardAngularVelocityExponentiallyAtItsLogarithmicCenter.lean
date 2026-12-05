import TwoAxisHelicoid.PaperAnyBackwardAngularMotionOnAShallowPhysicalOrderedMinimalSpiralForcesAFixedFactorLargerActualBackwardDerivativeWithinATrueUniversalLogarithmicDistance
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem on_every_genuine_ordered_shallow_physical_log_disk_the_central_backward_angular_velocity_is_exponentially_smaller_than_the_available_outer_angular_speed_budget
    (h:ℂ→ℝ)(a:ℂ)(s:ℝ)(su:|s|=1)(n:ℕ){V:ℝ}(vp:0≤V)
    (field:∀z∈closedBall a (32*(n:ℝ)),ContDiffAt ℝ 2 h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4)
    (turn:∀z∈closedBall a (32*(n:ℝ)),h z<h (z+(2*Real.pi) • (s • I)))
    (budget:∀z∈closedBall a (32*(n:ℝ)), -V≤fderiv ℝ h z (s • I)):
    -V/actualAngularReversalFactor^n≤fderiv ℝ h a (s • I):=by
  let A(z:ℂ):=fderiv ℝ h z (s • I)
  let k:=actualAngularReversalFactor
  have kp:0<k:=zero_lt_one.trans actualAngularReversalFactor_gt_one
  by_contra! bad
  let e:= -A a
  have ep:0<e:=by
    have p:0≤V/k^n:=div_nonneg vp (pow_pos kp _).le
    change A a < -V/k^n at bad
    rw [neg_div] at bad
    dsimp only [e]
    linarith
  have amp(i:ℕ)(hi:i≤n):∃w∈closedBall a (32*(i:ℝ)),A w≤ -(k^i*e):=by
    induction i with
    | zero=>exact ⟨a,by simp,by simp [e]⟩
    | succ i ih=>
      obtain ⟨q,hq,atq⟩:=ih (Nat.le_of_succ_le hi)
      have inext(w:ℂ)(hw:w∈ball q 32):w∈closedBall a (32*(i+1:ℕ)):=by
        have b:=dist_triangle w q a
        rw [mem_ball] at hw
        rw [mem_closedBall] at hq ⊢
        push_cast
        linarith
      have sub:closedBall a (32*(i+1:ℕ))⊆closedBall a (32*(n:ℝ)):=closedBall_subset_closedBall (by exact_mod_cast Nat.mul_le_mul_left 32 hi)
      have room:q∈closedBall a (32*(n:ℝ)):=sub (inext q (mem_ball_self (by norm_num)))
      obtain ⟨w,hw,large⟩:=one_backward_angular_velocity_on_a_genuine_ordered_shallow_minimal_sheet_forces_a_strictly_larger_backward_velocity_within_a_universal_true_logarithmic_distance h q s su (fun z hz=>field z (sub (inext z hz))) (turn q room) (mul_pos (pow_pos kp i) ep) atq
      refine ⟨w,by simpa only [Nat.cast_succ] using inext w hw,?_⟩
      simpa only [k,pow_succ] using (show A w≤ -(k^i*k*e) by nlinarith only [large.le])
  obtain ⟨w,room,large⟩:=amp n le_rfl
  have lo: -V≤A w:=budget w room
  have fail:V<k^n*e:=by
    change A a < -V/k^n at bad
    have t: A a * k^n < -V:=(lt_div_iff₀ (pow_pos kp n)).mp bad
    dsimp only [e]
    linarith only [show k^n* -A a= -(A a*k^n) by ring,t]
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_genuine_ordered_shallow_physical_log_disk_the_central_backward_angular_velocity_is_exponentially_smaller_than_the_available_outer_angular_speed_budget
