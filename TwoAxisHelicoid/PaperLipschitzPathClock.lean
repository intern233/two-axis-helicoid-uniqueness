import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology
open scoped Topology unitInterval

/-- Reparametrize a path by a continuous clock controlling all
subarc endpoint distances. Constant portions of the clock cause no loss. -/
theorem lipschitz_path_of_continuous_clock {M:Type*} [MetricSpace M] (f:unitInterval→M)
    (τ:C(unitInterval,ℝ)) (start:τ 0=0) (finish:0≤τ 1)
    (bound:∀ s t:unitInterval,dist (f s) (f t)≤|τ s-τ t|) :
    ∃ F:unitInterval→M,LipschitzWith ⟨τ 1,finish⟩ F ∧ F 0=f 0 ∧ F 1=f 1 ∧ range F⊆range f := by
  have pick (s:unitInterval) : ∃ t:unitInterval,τ t=(τ 1)*(s:ℝ):=by
    apply intermediate_value_univ 0 1 τ.continuous
    constructor
    · rw [start];exact mul_nonneg finish s.2.1
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left s.2.2 finish
  choose t h using pick
  let F:=f ∘ t
  have lip : LipschitzWith ⟨τ 1,finish⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro s u
    change dist (f (t s)) (f (t u))≤τ 1 * dist (s:ℝ) (u:ℝ)
    exact (bound _ _).trans_eq (by rw [h,h,←mul_sub,abs_mul,abs_of_nonneg finish,Real.dist_eq])
  have a:τ (t 0)=τ 0:=by rw [h,start];simp
  have b:τ (t 1)=τ 1:=by rw [h];simp
  refine ⟨F,lip,dist_le_zero.mp ?_,dist_le_zero.mp ?_,range_comp_subset_range _ _⟩
  · simpa only [F,Function.comp_apply,a,sub_self,abs_zero] using bound (t 0) 0
  · simpa only [F,Function.comp_apply,b,sub_self,abs_zero] using bound (t 1) 1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.lipschitz_path_of_continuous_clock
