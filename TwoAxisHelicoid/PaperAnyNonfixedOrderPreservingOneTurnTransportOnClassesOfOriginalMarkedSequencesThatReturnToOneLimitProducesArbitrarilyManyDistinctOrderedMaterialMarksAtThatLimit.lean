import TwoAxisHelicoid.PaperCanonicalSecondarySpatialPlaqueLiftsAreStableUnderTimeReparametrizationAndPreserveTheStrictHeightOrderOfDistinctInitialSpatialPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Iterating any admissible nonfixed ordered material return that keeps
the same spatial limit gives arbitrarily many simultaneous distinct
material samples approaching that limit. A choice of orientation may
depend on the original index. -/
theorem an_order_preserving_nonfixed_material_return_preserving_a_class_of_moving_seeds_produces_simultaneously_distinct_values_in_that_class_of_every_finite_cardinality
    {ι M:Type*}(l:Filter ι)(Good:(ι→M)→Prop)(R:ι→M→M→Prop)(H:ι→M→ℝ)
    (existsGood:∃q,Good q)
    (advance:∀q,Good q→∃u,Good u ∧ (∀ᶠ i in l,R i (q i) (u i)))
    (strict:∀ᶠ i in l,∀v w,R i v w→H i v≠H i w)
    (order:∀ᶠ i in l,∀v v' w w',R i v v'→R i w w'→H i v<H i w→H i v'<H i w')
    (N:ℕ):∃q:ℕ→ι→M,(∀j≤N,Good (q j)) ∧ (∀ᶠ i in l,(∀j<N,R i (q j i) (q (j+1) i)) ∧
      ((∀j≤N,∀k≤N,j<k→H i (q j i)<H i (q k i)) ∨
       (∀j≤N,∀k≤N,j<k→H i (q k i)<H i (q j i)))) := by
  classical
  have chain(n:ℕ):∃q:ℕ→ι→M,(∀j≤n,Good (q j)) ∧ ∀ᶠ i in l,∀j<n,R i (q j i) (q (j+1) i):=by
    induction n with
    | zero =>
      obtain ⟨v,hv⟩:=existsGood
      exact ⟨fun _=>v,fun _ _=>hv,Eventually.of_forall fun _=>by simp⟩
    | succ n ih =>
      obtain ⟨q,all,old⟩:=ih
      obtain ⟨v,good,next⟩:=advance (q n) (all _ le_rfl)
      let Q:=fun j=>if j=n+1 then v else q j
      refine ⟨Q,?_,?_⟩
      · intro j jn
        by_cases last:j=n+1
        · simpa only [Q,ite_eq_left last] using good
        · simpa only [Q,ite_eq_right last] using all j (by omega)
      filter_upwards [old,next] with i old next
      intro j hj
      have first:Q j=q j:=by simp only [Q,ite_eq_right (by omega:j≠n+1)]
      rw [first]
      by_cases endj:j=n
      · subst j
        simpa only [Q,ite_eq_left rfl] using next
      · rw [show Q (j+1)=q (j+1) by simp only [Q,ite_eq_right (by omega:j+1≠n+1)]]
        exact old j (by omega)
  obtain ⟨q,all,steps⟩:=chain N
  refine ⟨q,all,?_⟩
  filter_upwards [steps,strict,order] with i edge fix mono
  refine ⟨edge,?_⟩
  by_cases zero:N=0
  · left;omega
  have first:=edge 0 (by omega)
  have finiteStep (h:ℕ→ℝ)(up:∀j<N,h j<h (j+1)):∀j≤N,∀k≤N,j<k→h j<h k:=by
    intro j _ k kn jk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases same:j=k
      · subst j;exact up k (by omega)
      · exact (ih (by omega) (by omega)).trans (up k (by omega))
  rcases lt_or_gt_of_ne (fix _ _ first) with rise|fall
  · left
    apply finiteStep (fun j=>H i (q j i))
    intro j hn
    induction j with
    | zero => exact rise
    | succ j ih => exact mono _ _ _ _ (edge j (by omega)) (edge (j+1) hn) (ih (by omega))
  · right
    have neg:∀j<N,-H i (q j i)< -H i (q (j+1) i):=by
      intro j hn
      apply neg_lt_neg
      induction j with
      | zero => exact fall
      | succ j ih => exact mono _ _ _ _ (edge (j+1) hn) (edge j (by omega)) (ih (by omega))
    intro j jn k kn jk
    exact neg_lt_neg_iff.mp (finiteStep (fun a=> -H i (q a i)) neg j jn k kn jk)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_order_preserving_nonfixed_material_return_preserving_a_class_of_moving_seeds_produces_simultaneously_distinct_values_in_that_class_of_every_finite_cardinality
