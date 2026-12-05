import TwoAxisHelicoid.PaperForAnyTrueOrderedAngularFullTurnOfAnActualShallowMinimalGraphItsRelativePhysicalSeparationBecomesSpatiallyConstantOnRecenteredExhaustingLogarithmicDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
theorem a_local_budget_on_just_one_angular_turn_and_a_local_budget_on_true_successive_turn_jumps_control_an_entire_bounded_logarithmic_window_with_no_prior_bounds_on_the_other_turns
    {l:Filter ℕ}(F:ℕ→ℂ→ℝ){T:ℝ}(tp:0<T)
    (base:∀R:ℝ,∃M:ℝ,∀ᶠ i in l,∀z∈ball (0:ℂ) R,0≤z.im → z.im≤T → |F i z|≤M)
    (jumps:∀R:ℝ,∃K:ℝ,∀ᶠ i in l,∀z∈ball (0:ℂ) R,|F i (z+T • I)-F i z|≤K):
    ∀R:ℝ,∃M:ℝ,∀ᶠ i in l,∀z∈ball (0:ℂ) R,|F i z|≤M:=by
  let p:=T • I
  have normp:‖p‖=T:=by simp only [p,norm_smul,Real.norm_eq_abs,Complex.norm_I,abs_of_pos tp,mul_one]
  have pi':p.im=T:=by simp [p]
  have layers(k:ℕ)(R:ℝ):∃M:ℝ,∀ᶠ i in l,∀z∈ball (0:ℂ) R,-(k:ℝ)*T≤z.im → z.im≤((k:ℝ)+1)*T → |F i z|≤M:=by
    induction k generalizing R with
    | zero =>simpa using base R
    | succ k ih =>
      obtain ⟨M,bound⟩:=ih (R+T)
      obtain ⟨K,jump⟩:=jumps (R+T)
      refine ⟨M+|K|,?_⟩
      filter_upwards [bound,jump] with i bd jl z hz lo hi
      push_cast at lo hi
      have ex:z∈ball (0:ℂ) (R+T):=ball_subset_ball (by linarith) hz
      have lowz:0≤(k:ℝ)*T:=mul_nonneg (Nat.cast_nonneg k) tp.le
      by_cases below:z.im< -(k:ℝ)*T
      · have b:z+p∈ball (0:ℂ) (R+T):=mem_ball_zero_iff.mpr ((norm_add_le z p).trans_lt (by rw [normp];linarith only [mem_ball_zero_iff.mp hz]))
        have iz:(z+p).im=z.im+T:=by rw [Complex.add_im,pi']
        have upper:=bd _ b (by rw [iz];nlinarith only [lo]) (by rw [iz];nlinarith only [below,lowz,tp])
        have fee:=abs_sub_comm (F i (z+p)) (F i z)
        have tr:=abs_sub_le (F i z) (F i (z+p)) 0
        simp only [sub_zero] at tr
        calc _≤|F i z-F i (z+p)|+|F i (z+p)|:=tr
             _≤|K|+M:=add_le_add ((fee ▸ jl z ex).trans (le_abs_self K)) upper
             _=_:=add_comm _ _
      · by_cases high:((k:ℝ)+1)*T<z.im
        · have b:z-p∈ball (0:ℂ) (R+T):=mem_ball_zero_iff.mpr ((norm_sub_le z p).trans_lt (by rw [normp];linarith only [mem_ball_zero_iff.mp hz]))
          have iz:(z-p).im=z.im-T:=by rw [Complex.sub_im,pi']
          have upper:=bd _ b (by rw [iz];nlinarith only [high,lowz,tp]) (by rw [iz];nlinarith only [hi])
          have fee:=jl (z-p) b
          change |F i (z-p+p)-F i (z-p)|≤K at fee
          rw [sub_add_cancel] at fee
          have tr:=abs_sub_le (F i z) (F i (z-p)) 0
          simp only [sub_zero] at tr
          linarith only [tr,fee,upper,le_abs_self K]
        · exact (bd _ ex (le_of_not_gt below) (le_of_not_gt high)).trans (le_add_of_nonneg_right (abs_nonneg _))
  intro R
  obtain ⟨k,large⟩:=exists_nat_gt (|R|/T)
  have cover:|R|<(k:ℝ)*T:=(div_lt_iff₀ tp).mp large
  obtain ⟨M,bd⟩:=layers k R
  refine ⟨M,bd.mono ?_⟩
  intro i input z hz
  have im:= (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  exact input _ hz (by linarith only [neg_abs_le z.im,im,le_abs_self R,cover]) (by nlinarith only [le_abs_self z.im,im,le_abs_self R,cover,tp])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_local_budget_on_just_one_angular_turn_and_a_local_budget_on_true_successive_turn_jumps_control_an_entire_bounded_logarithmic_window_with_no_prior_bounds_on_the_other_turns
