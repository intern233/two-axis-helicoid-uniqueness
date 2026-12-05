import Mathlib.Analysis.Complex.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Real
open scoped Topology

/-- The real part of a single-valued holomorphic function on a punctured disk
has a constant circle mean even at an essential singularity. In particular
a lower bound on any full small circle bounds the same fixed real number. -/
theorem a_common_lower_bound_on_any_circle_bounds_the_same_real_mean_of_a_holomorphic_puncture
    {R:ℝ}(pR:0<R)(F:ℂ→ℂ)(an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<R}) :
    ∃ m : ℝ, ∀ r : ℝ, 0 < r → r ≤ R / 2 →
      circleAverage (fun z=>(F z).re) 0 r=m ∧
      ∀ b : ℝ, (∀ z : ℂ, ‖z‖ = r → b ≤ (F z).re) → b ≤ m:=by
  refine ⟨(circleAverage F 0 (R/2)).re,?_⟩
  intro r pr small
  have eq:=Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c:=(0:ℂ)) (f:=F) pr small (s:=∅) countable_empty (by
      apply an.continuousOn.mono
      intro z hz
      obtain ⟨up,lo⟩:=hz
      simp only [mem_closedBall_zero_iff,mem_ball_zero_iff,not_lt] at up lo
      exact ⟨pr.trans_le lo,up.trans_lt (half_lt_self pR)⟩) (by
      rintro z ⟨⟨up,lo⟩,_⟩
      simp only [mem_ball_zero_iff,mem_closedBall_zero_iff,not_le] at up lo
      exact (an z ⟨pr.trans lo,up.trans (half_lt_self pR)⟩).differentiableAt)
  have avg:circleAverage F 0 r=circleAverage F 0 (R/2):=by
    rw [circleAverage_eq_circleIntegral pr.ne',circleAverage_eq_circleIntegral (half_pos pR).ne',eq]
  have co:ContinuousOn F (sphere 0 r):=an.continuousOn.mono (by
    intro z hz
    have e:‖z‖=r:=by simpa [mem_sphere,dist_zero_right] using hz
    exact ⟨e ▸ pr,e ▸ small.trans_lt (half_lt_self pR)⟩)
  have mean:circleAverage (fun z=>(F z).re) 0 r=(circleAverage F 0 (R/2)).re:=
    (Complex.reCLM.circleAverage_comp_comm (co.circleIntegrable pr.le)).trans (congrArg Complex.re avg)
  refine ⟨mean,?_⟩
  intro b lower
  rw [←mean,←circleAverage_const b (0:ℂ) r]
  apply circleAverage_mono (continuous_const.continuousOn.circleIntegrable pr.le)
    ((Complex.continuous_re.comp_continuousOn co).circleIntegrable pr.le)
  intro z hz
  apply lower
  simpa [mem_sphere,dist_zero_right,abs_of_pos pr] using hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_common_lower_bound_on_any_circle_bounds_the_same_real_mean_of_a_holomorphic_puncture
