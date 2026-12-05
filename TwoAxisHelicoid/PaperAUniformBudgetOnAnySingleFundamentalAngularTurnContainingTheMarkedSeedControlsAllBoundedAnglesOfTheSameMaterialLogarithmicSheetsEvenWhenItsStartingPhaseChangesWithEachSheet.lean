import TwoAxisHelicoid.PaperForAnySequenceOfTrueAngularObservablesUniformBoundednessOnOnePhysicalAngleTurnAndLocallyBoundedMaterialTurnJumpsGiveLocalBoundednessOnAllAnglesWithoutAnAngularGrowthEnvelope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
theorem a_budget_on_one_arbitrarily_phased_real_angular_turn_containing_the_marker_and_locally_bounded_true_turn_jumps_propagates_to_every_bounded_logarithmic_window
    {l:Filter ℕ}(F:ℕ→ℂ→ℝ){T:ℝ}(tp:0<T)(b:ℕ→ℝ)(phase:∀i,b i∈Icc (-T) 0)
    (base:∀R:ℝ,∃M:ℝ,∀ᶠ i in l,∀z∈ball (0:ℂ) R,b i≤z.im → z.im≤b i+T → |F i z|≤M)
    (jumps:∀R:ℝ,∃K:ℝ,∀ᶠ i in l,∀z∈ball (0:ℂ) R,|F i (z+T • I)-F i z|≤K):
    ∀R:ℝ,∃M:ℝ,∀ᶠ i in l,∀z∈ball (0:ℂ) R,|F i z|≤M:=by
  let p:=T • I
  have np:‖p‖=T:=by simp only [p,norm_smul,Real.norm_eq_abs,Complex.norm_I,abs_of_pos tp,mul_one]
  have im:p.im=T:=by simp [p]
  apply a_local_budget_on_just_one_angular_turn_and_a_local_budget_on_true_successive_turn_jumps_control_an_entire_bounded_logarithmic_window_with_no_prior_bounds_on_the_other_turns F tp _ jumps
  intro R
  obtain ⟨M,bd⟩:=base (R+T)
  obtain ⟨K,jm⟩:=jumps (R+T)
  refine ⟨M+|K|,?_⟩
  filter_upwards [bd,jm] with i bound jump z hz lo hi
  by_cases yes:z.im≤b i+T
  · exact (bound z (ball_subset_ball (by linarith : R≤R+T) hz) ((phase i).2.trans lo) yes).trans (le_add_of_nonneg_right (abs_nonneg _))
  · let y:=z-p
    have yy:y∈ball (0:ℂ) (R+T):=mem_ball_zero_iff.mpr ((norm_sub_le z p).trans_lt (by rw [np];linarith only [mem_ball_zero_iff.mp hz]))
    have im':y.im=z.im-T:=by simp only [y,Complex.sub_im,im]
    have small:=bound y yy (by rw [im'];linarith only [lt_of_not_ge yes]) (by rw [im'];linarith only [hi,(phase i).1])
    have side:=jump y yy
    rw [show y+T • I=z from sub_add_cancel z p] at side
    have tr:=abs_sub_le (F i z) (F i y) 0
    simp only [sub_zero] at tr
    linarith only [tr,side,small,le_abs_self K]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_budget_on_one_arbitrarily_phased_real_angular_turn_containing_the_marker_and_locally_bounded_true_turn_jumps_propagates_to_every_bounded_logarithmic_window
