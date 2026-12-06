import TwoAxisHelicoid.SublinearSeparationLogFlux
import Mathlib.Analysis.Calculus.ContDiff.Deriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology ContDiff

theorem positive_part_to_any_integral_power_at_least_two_is_continuously_differentiable_with_its_exact_derivative_at_every_real_level
    (n:ℕ):
    let f:ℝ→ℝ:=fun x=>(max x 0)^(n+2)
    (∀x:ℝ,HasDerivAt f (((n:ℝ)+2)*(max x 0)^(n+1)) x) ∧ ContDiff ℝ 1 f:=by
  intro f
  have pos(x:ℝ):HasDerivAt (fun t:ℝ=>t^(n+2)) (((n:ℝ)+2)*x^(n+1)) x:=by
    simpa [Nat.cast_add] using hasDerivAt_pow (n+2) x
  have h(x:ℝ):HasDerivAt f (((n:ℝ)+2)*(max x 0)^(n+1)) x:=by
    rcases lt_trichotomy x 0 with neg|rfl|positive
    · rw [max_eq_right neg.le,zero_pow (by omega : n+1≠0),mul_zero]
      apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds neg] with t ht
      simp [f,max_eq_right ht.le]
    · simp only [max_self,zero_pow (by omega : n+1≠0),mul_zero]
      have left:HasDerivWithinAt f 0 (Iic 0) 0:=(hasDerivWithinAt_const 0 (Iic 0) (0:ℝ)).congr_of_mem (fun z hz=>by simp [f,max_eq_right (show z≤0 from hz)]) (by simp)
      have right:HasDerivWithinAt f 0 (Ici 0) 0:=by
        have d:HasDerivWithinAt (fun t:ℝ=>t^(n+2)) 0 (Ici 0) 0:=by simpa using (pos 0).hasDerivWithinAt (s:=Ici 0)
        exact d.congr_of_mem (fun z hz=>by simp [f,max_eq_left (show 0≤z from hz)]) (by simp)
      simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using left.union right
    · rw [max_eq_left positive.le]
      apply (pos x).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds positive] with t ht
      simp [f,max_eq_left ht.le]
  refine ⟨h,contDiff_one_iff_deriv.mpr ⟨fun x=>(h x).differentiableAt,?_⟩⟩
  rw [show deriv f=(fun x:ℝ=>((n:ℝ)+2)*(max x 0)^(n+1)) from funext fun x=>(h x).deriv]
  fun_prop
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_part_to_any_integral_power_at_least_two_is_continuously_differentiable_with_its_exact_derivative_at_every_real_level
