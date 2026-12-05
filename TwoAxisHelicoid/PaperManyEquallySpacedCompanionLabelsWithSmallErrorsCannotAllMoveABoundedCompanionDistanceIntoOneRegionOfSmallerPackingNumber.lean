import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric

/-- A packing bound on the targets and a fixed cost on each move force at
least one source label to be unreachable. Labels are measured relative to
one anchor that is allowed to depend on the sample. -/
theorem one_of_many_widely_spaced_scalar_companion_samples_cannot_be_joined_with_bounded_cost_to_a_set_of_smaller_companion_packing_number
    {M V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]{n:V}(un:‖n‖=1)
    (Q:M→V)(F:Fin (N+1)→M)(u:M)(E:Set M)(link:M→M→Prop){B:ℝ}(bp:0≤B)
    (labels:∀k:Fin (N+1),|inner ℝ (Q (F k)-Q u) n-(k.val:ℝ)*(2*B+6)|<1)
    (cost:∀k:Fin (N+1),∀q∈E,link (F k) q→|inner ℝ (Q q-Q (F k)) n|≤B+1)
    (packing:∀g:Fin (N+1)→M,(∀k,g k∈E)→∃j k:Fin (N+1),j≠k ∧ dist (Q (g j)) (Q (g k))≤1):
    ∃k:Fin (N+1),∀q∈E,¬link (F k) q := by
  classical
  by_contra! reach
  choose g inE short using reach
  obtain ⟨j,k,ne,bd⟩:=packing g inE
  let h:=fun p:M=>inner ℝ (Q p) n
  have error(t:Fin (N+1)):|h (F t)-h u-(t.val:ℝ)*(2*B+6)|<1:=by simpa only [h,inner_sub_left] using labels t
  have travel(t:Fin (N+1)):|h (g t)-h (F t)|≤B+1:=by simpa only [h,inner_sub_left] using cost t (g t) (inE t) (short t)
  have near:|h (g j)-h (g k)|≤1:=by
    have est:=abs_real_inner_le_norm (Q (g j)-Q (g k)) n
    rw [un,mul_one,inner_sub_left,←dist_eq_norm] at est
    exact est.trans bd
  have impossible(j k:Fin (N+1))(lt:j<k)(close:|h (g j)-h (g k)|≤1):False:=by
    have jump:(j.val:ℝ)+1≤(k.val:ℝ):=by exact_mod_cast (show j.val+1≤k.val from lt)
    have factor:0≤2*B+6:=by linarith only [bp]
    nlinarith only [mul_le_mul_of_nonneg_right jump factor,(abs_lt.mp (error j)).2,(abs_lt.mp (error k)).1,
      (abs_le.mp (travel j)).2,(abs_le.mp (travel k)).1,(abs_le.mp close).1]
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact impossible j k lt near
  · exact impossible k j gt (by rwa [abs_sub_comm])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_of_many_widely_spaced_scalar_companion_samples_cannot_be_joined_with_bounded_cost_to_a_set_of_smaller_companion_packing_number
