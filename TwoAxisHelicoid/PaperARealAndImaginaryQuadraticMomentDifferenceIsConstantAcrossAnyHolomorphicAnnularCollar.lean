import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleAverage
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Metric Filter Topology Complex MeasureTheory
open scoped Topology

theorem all_annular_complex_circle_averages_of_a_holomorphic_function_agree
    {r R u v:ℝ}(rp:0<r)(hu:u∈Ioo r R)(hv:v∈Ioo r R)
    {F:ℂ→ℂ}(hol:AnalyticOnNhd ℂ F {z:ℂ|r<‖z‖ ∧ ‖z‖<R}):
    Real.circleAverage F 0 u=Real.circleAverage F 0 v:=by
  have same(a b:ℝ)(ha:r<a)(hab:a≤b)(hb:b<R):Real.circleAverage F 0 b=Real.circleAverage F 0 a:=by
    have pa:=rp.trans ha
    have pb:=pa.trans_le hab
    rw [Real.circleAverage_eq_circleIntegral pb.ne',Real.circleAverage_eq_circleIntegral pa.ne']
    congr 1
    apply Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable pa hab (s:=∅) countable_empty
    · apply hol.continuousOn.mono
      intro z h
      exact ⟨ha.trans_le (le_of_not_gt (fun hlt=>h.2 (mem_ball_zero_iff.mpr hlt))),(mem_closedBall_zero_iff.mp h.1).trans_lt hb⟩
    · intro z h
      exact (hol z ⟨ha.trans (lt_of_not_ge (fun hle=>h.1.2 (mem_closedBall_zero_iff.mpr hle))),(mem_ball_zero_iff.mp h.1.1).trans hb⟩).differentiableAt
  rcases le_total u v with h|h
  · exact (same u v hu.1 h hv.2).symm
  · exact same v u hv.1 h hu.2

theorem the_angular_mean_of_squared_real_height_minus_squared_conjugate_height_is_constant
    {r R:ℝ}(rp:0<r)(rr:r<R){H:ℂ→ℂ}(hol:AnalyticOnNhd ℂ H {z:ℂ|r<‖z‖ ∧ ‖z‖<R}):
    ∃C:ℝ,∀u∈Ioo r R,
      Real.circleAverage (fun z=>(H z).re^2) 0 u-Real.circleAverage (fun z=>(H z).im^2) 0 u=C:=by
  let F:=fun z=>(H z)^2
  obtain ⟨v,rv,vr⟩:=exists_between rr
  refine ⟨(Real.circleAverage F 0 v).re,?_⟩
  intro u hu
  have inc:sphere (0:ℂ) u⊆{z:ℂ|r<‖z‖ ∧ ‖z‖<R}:=by
    intro z hz
    change r<‖z‖ ∧ ‖z‖<R
    rw [mem_sphere_zero_iff_norm.mp hz];exact hu
  have cont:=hol.continuousOn.mono inc
  have pu:0≤u:=(rp.trans hu.1).le
  have re:CircleIntegrable (fun z=>(H z).re^2) 0 u:=((Complex.continuous_re.comp_continuousOn cont).pow 2).circleIntegrable pu
  have im:CircleIntegrable (fun z=>(H z).im^2) 0 u:=((Complex.continuous_im.comp_continuousOn cont).pow 2).circleIntegrable pu
  have cf:CircleIntegrable F 0 u:=(cont.pow 2).circleIntegrable pu
  rw [←Real.circleAverage_fun_sub re im]
  have identity:(fun z=>(H z).re^2-(H z).im^2)=Complex.reCLM ∘ F:=by
    funext z
    change _=((H z)^2).re
    simp only [pow_two,Complex.mul_re]
  rw [identity,Complex.reCLM.circleAverage_comp_comm cf]
  exact congrArg Complex.re (all_annular_complex_circle_averages_of_a_holomorphic_function_agree (F:=F) rp hu ⟨rv,vr⟩ (hol.pow 2))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_annular_complex_circle_averages_of_a_holomorphic_function_agree
#print axioms TwoAxisHelicoid.Paper.the_angular_mean_of_squared_real_height_minus_squared_conjugate_height_is_constant
