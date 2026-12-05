import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.Ultrafilter.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology BigOperators

/-- If the number of distinct labels sampled in one compact space
diverges, one single limiting point sees arbitrarily many distinct
labels in *each* of its neighbourhoods along the very same ultrafilter.
A label may occur at many unrelated physical points. -/
theorem an_unbounded_number_of_distinct_labels_on_a_compact_set_concentrates_at_one_point_on_the_same_ultrafilter
    {ι W C:Type*}[TopologicalSpace W](l:Ultrafilter ι)(K:Set W)(ck:IsCompact K)
    (record:ι→C→W→Prop):
    let seen:=fun i:ι=>(fun U:Set W=>{c:C | ∃x∈K,x∈U ∧ record i c x})
    (∀i,(seen i univ).Finite)→Tendsto (fun i=>(seen i univ).ncard) (l:Filter ι) atTop→
    ∃x∈K,∀U∈𝓝 x,Tendsto (fun i=>(seen i U).ncard) (l:Filter ι) atTop:=by
  classical
  intro seen finite big
  have mono(i:ι){U V:Set W}(sub:U⊆V):seen i U⊆seen i V:=by
    rintro c ⟨x,xk,xu,hit⟩
    exact ⟨x,xk,sub xu,hit⟩
  have fin(i:ι)(U:Set W):(seen i U).Finite:=(finite i).subset (mono i (subset_univ _))
  by_contra no
  have localFailure(p:K):∃O:Set W,IsOpen O ∧ p.val∈O ∧ ∃m:ℕ,∀ᶠ i in (l:Filter ι),(seen i O).ncard≤m:=by
    have fails:¬∀U∈𝓝 p.val,Tendsto (fun i=>(seen i U).ncard) (l:Filter ι) atTop:=fun ok=>no ⟨p,p.property,ok⟩
    obtain ⟨V,wrong⟩:=not_forall.mp fails
    have near:V∈𝓝 p.val:=by by_contra neg;exact wrong (fun hv=>(neg hv).elim)
    obtain ⟨O,sub,op,mem⟩:=_root_.mem_nhds_iff.mp near
    have nt:¬Tendsto (fun i=>(seen i V).ncard) (l:Filter ι) atTop:=fun yes=>wrong (fun _=>yes)
    obtain ⟨m,absent⟩:=not_forall.mp (fun all=>nt (tendsto_atTop.mpr all))
    have low:∀ᶠ i in (l:Filter ι),¬m≤(seen i V).ncard:=Ultrafilter.eventually_not.mpr absent
    refine ⟨O,op,mem,m,?_⟩
    filter_upwards [low] with i hi
    exact (ncard_le_ncard (mono i sub) (fin i V)).trans (le_of_lt (lt_of_not_ge hi))
  choose O opened contains m bounded using localFailure
  obtain ⟨s,covers⟩:=ck.elim_finite_subcover O opened (fun x xk=>mem_iUnion.mpr ⟨⟨x,xk⟩,contains _⟩)
  have estimates:∀ᶠ i in (l:Filter ι),∀p∈s,(seen i (O p)).ncard≤m p:=s.eventually_all.mpr (fun p _=>bounded p)
  obtain ⟨i,all,large⟩:=(estimates.and (big.eventually_gt_atTop (∑p∈s,m p))).exists
  have coversLabels:seen i univ⊆⋃p∈s,seen i (O p):=by
    rintro c ⟨x,xk,_,hit⟩
    obtain ⟨p,bel⟩:=mem_iUnion.mp (covers xk)
    obtain ⟨ps,xo⟩:=mem_iUnion.mp bel
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨ps,x,xk,xo,hit⟩⟩
  have finiteUnion:(⋃p∈s,seen i (O p)).Finite:=s.finite_toSet.biUnion fun p _=>fin i (O p)
  exact large.not_ge ((ncard_le_ncard coversLabels finiteUnion).trans
    ((s.set_ncard_biUnion_le (fun p=>seen i (O p))).trans (Finset.sum_le_sum all)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_unbounded_number_of_distinct_labels_on_a_compact_set_concentrates_at_one_point_on_the_same_ultrafilter
