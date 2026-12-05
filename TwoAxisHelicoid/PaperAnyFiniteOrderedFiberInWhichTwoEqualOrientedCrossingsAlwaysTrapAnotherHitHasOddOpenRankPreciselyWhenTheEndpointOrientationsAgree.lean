import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set
private theorem finite_alt (K:Set ℝ)(flag:ℝ→Bool)
    (cross:∀u∈K,∀v∈K,u<v → flag u=flag v → ∃x∈K,u<x ∧ x<v)
    (S:Finset ℝ)(lo hi:ℝ)(lt:lo<hi)(a:lo∈K)(b:hi∈K)(exactFiber:∀x,x∈S ↔ x∈Ioo lo hi ∧ x∈K):
    flag lo=flag hi ↔ Odd S.card:=by
  classical
  induction S using Finset.induction_on_min generalizing lo hi with
  | empty =>
    have ne:flag lo≠flag hi:=by
      intro eq
      obtain ⟨x,hit,p,q⟩:=cross lo a hi b lt eq
      exact Finset.notMem_empty x ((exactFiber x).2 ⟨⟨p,q⟩,hit⟩)
    simp [ne]
  | insert m S minimal ih =>
    have mid: m∈Ioo lo hi ∧ m∈K:=(exactFiber m).1 (Finset.mem_insert_self _ _)
    have ne:flag lo≠flag m:=by
      intro eq
      obtain ⟨x,hit,p,q⟩:=cross lo a m mid.2 mid.1.1 eq
      have inside: x∈insert m S:=(exactFiber x).2 ⟨⟨p,q.trans mid.1.2⟩,hit⟩
      rcases Finset.mem_insert.mp inside with rfl|rest
      · exact lt_irrefl _ q
      · exact (minimal x rest).not_gt q
    have rest:∀x,x∈S ↔ x∈Ioo m hi ∧ x∈K:=by
      intro x
      constructor
      · intro h
        have s:=(exactFiber x).1 (Finset.mem_insert_of_mem h)
        exact ⟨⟨minimal x h,s.1.2⟩,s.2⟩
      · rintro ⟨⟨hx,hy⟩,hk⟩
        have s:=(exactFiber x).2 ⟨⟨mid.1.1.trans hx,hy⟩,hk⟩
        exact (Finset.mem_insert.mp s).resolve_left hx.ne'
    have law:=ih m hi mid.1.2 mid.2 b rest
    have flip:flag lo=flag hi ↔ flag m≠flag hi:=by
      cases p:flag lo <;> cases q:flag m <;> cases z:flag hi <;> simp_all
    rw [Finset.card_insert_of_notMem (fun h=>(lt_irrefl m) (minimal m h)),Nat.odd_add_one,←law,flip]
theorem whenever_two_equal_crossing_signs_force_an_intermediate_hit_a_finite_ordered_open_fiber_has_odd_cardinality_exactly_when_its_two_endpoint_signs_agree (K:Set ℝ)(flag:ℝ→Bool)(lo hi:ℝ)(lt:lo<hi)(a:lo∈K)(b:hi∈K)
    (cross:∀u∈K,∀v∈K,u<v → flag u=flag v → ∃x∈K,u<x ∧ x<v)
    (fin:({x:ℝ|x∈Ioo lo hi ∧ x∈K}:Set ℝ).Finite):
    (flag lo=flag hi) ↔ Odd (Nat.card {x:ℝ|x∈Ioo lo hi ∧ x∈K}):=by
  classical
  let S:=fin.toFinset
  have law:=finite_alt K flag cross S lo hi lt a b (fun x=>fin.mem_toFinset)
  change flag lo=flag hi ↔ Odd ({x:ℝ|x∈Ioo lo hi ∧ x∈K}:Set ℝ).ncard
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact law
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.whenever_two_equal_crossing_signs_force_an_intermediate_hit_a_finite_ordered_open_fiber_has_odd_cardinality_exactly_when_its_two_endpoint_signs_agree
