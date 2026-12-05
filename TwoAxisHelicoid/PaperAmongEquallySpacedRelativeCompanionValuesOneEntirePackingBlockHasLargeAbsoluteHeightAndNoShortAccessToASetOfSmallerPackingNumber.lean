import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric

/-- A packing bound on the targets and a fixed cost on each move force at
least one source label to be unreachable. Labels are measured relative to
one anchor that is allowed to depend on the sample. -/
private theorem shifted_widely_spaced_scalar_companion_samples_cannot_be_joined_with_bounded_cost_to_a_set_of_smaller_companion_packing_number
    {M V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]{n:V}(un:‖n‖=1)
    (Q:M→V)(F:Fin (N+1)→M)(u:M)(E:Set M)(link:M→M→Prop){B:ℝ}(θ:ℝ)(bp:0≤B)
    (labels:∀k:Fin (N+1),|inner ℝ (Q (F k)-Q u) n-θ-(k.val:ℝ)*(2*B+6)|<1)
    (cost:∀k:Fin (N+1),∀q∈E,link (F k) q→|inner ℝ (Q q-Q (F k)) n|≤B+1)
    (packing:∀g:Fin (N+1)→M,(∀k,g k∈E)→∃j k:Fin (N+1),j≠k ∧ dist (Q (g j)) (Q (g k))≤1):
    ∃k:Fin (N+1),∀q∈E,¬link (F k) q := by
  classical
  by_contra! reach
  choose g inE short using reach
  obtain ⟨j,k,ne,bd⟩:=packing g inE
  let h:=fun p:M=>inner ℝ (Q p) n
  have error(t:Fin (N+1)):|h (F t)-h u-θ-(t.val:ℝ)*(2*B+6)|<1:=by simpa only [h,inner_sub_left] using labels t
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

/-- A relative companion interval supplies a whole arithmetic block outside
a prescribed absolute height range, even when its anchor moves arbitrarily. -/
theorem arbitrarily_long_relative_companion_intervals_have_a_large_absolute_companion_value_with_no_short_access_to_a_region_of_smaller_packing_number
    {M V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]{n:V}(un:‖n‖=1)
    (Q:M→V)(u:M)(E:Set M)(link:M→M→Prop){B A:ℝ}(bp:0≤B)(ap:0≤A)
    (N:ℕ):
    let d:=2*B+6
    let U:=(N:ℝ)*d
    let L:=2*A+2*U+4
    ∀F:Icc (0:ℝ) L→M,
      (∀k,|inner ℝ (Q (F k)-Q u) n-k.val|<1)→
      (∀k,∀q∈E,link (F k) q→|inner ℝ (Q q-Q (F k)) n|≤B+1)→
      (∀g:Fin (N+1)→M,(∀k,g k∈E)→∃j k:Fin (N+1),j≠k ∧ dist (Q (g j)) (Q (g k))≤1)→
      ∃k:Icc (0:ℝ) L,A < |inner ℝ (Q (F k)) n| ∧ ∀q∈E,¬link (F k) q := by
  intro d U L F labels cost packing
  have dp:0≤d:=by dsimp only [d];linarith
  have up:0≤U:=mul_nonneg (Nat.cast_nonneg _) dp
  let v:=inner ℝ (Q u) n
  let θ:=if v≤ -(A+U+2) then 0 else 2*A+U+4
  have θp:0≤θ:=by dsimp only [θ];split_ifs <;> linarith only [ap,up]
  have θl:θ+U≤L:=by dsimp only [θ,L];split_ifs <;> linarith only [ap,up]
  have part(k:Fin (N+1)):0≤(k.val:ℝ)*d ∧ (k.val:ℝ)*d≤U:=
    ⟨mul_nonneg (Nat.cast_nonneg _) dp,mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt_succ k.isLt)) dp⟩
  let I:=fun k:Fin (N+1)=>(⟨θ+(k.val:ℝ)*d,⟨add_nonneg θp (part k).1,by linarith only [θl,(part k).2]⟩⟩:Icc 0 L)
  have shift(k:Fin (N+1)):|inner ℝ (Q (F (I k))-Q u) n-θ-(k.val:ℝ)*(2*B+6)|<1:=by simpa only [I,d,sub_add_eq_sub_sub] using labels (I k)
  obtain ⟨k,deny⟩:=shifted_widely_spaced_scalar_companion_samples_cannot_be_joined_with_bounded_cost_to_a_set_of_smaller_companion_packing_number un Q (F ∘ I) u E link θ bp shift (fun k=>cost (I k)) packing
  refine ⟨I k,?_,deny⟩
  have err:=abs_lt.mp (labels (I k))
  change -1 < inner ℝ (Q (F (I k))-Q u) n-(θ+(k.val:ℝ)*d) ∧ _ at err
  rw [inner_sub_left] at err
  change -1 < inner ℝ (Q (F (I k))) n-v-(θ+(k.val:ℝ)*d) ∧ inner ℝ (Q (F (I k))) n-v-(θ+(k.val:ℝ)*d)<1 at err
  by_cases low:v≤ -(A+U+2)
  · rw [show θ=0 from by simp only [θ,low,ite_true]] at err
    exact lt_of_lt_of_le (by linarith only [err.2,low,(part k).2] : A< -(inner ℝ (Q (F (I k))) n)) (neg_le_abs _)
  · rw [show θ=2*A+U+4 from by simp only [θ,low,ite_false]] at err
    exact lt_of_lt_of_le (by linarith only [err.1,lt_of_not_ge low,(part k).1] : A< inner ℝ (Q (F (I k))) n) (le_abs_self _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_long_relative_companion_intervals_have_a_large_absolute_companion_value_with_no_short_access_to_a_region_of_smaller_packing_number
