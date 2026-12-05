import TwoAxisHelicoid.PaperBothTailsOfAProperPhysicalLineReachEverySphereBeyondTheMarkedRadius
import Mathlib.Data.Set.Card.Arithmetic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Distinct whole components of a locally connected physical section
are locally finite on compact subsets. -/
theorem a_compact_set_meets_only_finitely_many_open_connected_components
    {T:Type*}[TopologicalSpace T](K:Set T)(ck:IsCompact K)(op:∀p:T,IsOpen (connectedComponent p)):
    (connectedComponent '' K).Finite:=by
  classical
  obtain ⟨s,cv⟩:=ck.elim_finite_subcover connectedComponent op (fun x _=>mem_iUnion.mpr ⟨x,mem_connectedComponent⟩)
  apply (s.finite_toSet.image connectedComponent).subset
  rintro _ ⟨p,pk,rfl⟩
  obtain ⟨q,bel⟩:=mem_iUnion.mp (cv pk)
  obtain ⟨qs,pq⟩:=mem_iUnion.mp bel
  exact ⟨q,qs,connectedComponent_eq pq⟩

/-- Infinitely many distinct properly escaping real-line components
force the number crossing the *exact Euclidean sphere* of radius R to
tend to infinity with R, for the full radius variable. -/
theorem infinitely_many_proper_real_line_components_force_diverging_counts_on_every_sufficiently_large_exact_sphere
    {T:Type*}[TopologicalSpace T](X:T→E3)(proper:IsProperMap X)(op:∀p:T,IsOpen (connectedComponent p))
    (many:(range (connectedComponent:T→Set T)).Infinite)
    (line:∀p:T,∃e:ℝ≃ₜconnectedComponent p,IsProperMap (fun t=>X (e t).val)):
    let seen:=fun R:ℝ=>connectedComponent '' {p:T|‖X p‖=R}
    (∀R,(seen R).Finite) ∧ Tendsto (fun R=>(seen R).ncard) atTop atTop:=by
  classical
  intro seen
  have fin(R:ℝ):(seen R).Finite:=by
    apply a_compact_set_meets_only_finitely_many_open_connected_components _ _ op
    have sub:{p:T|‖X p‖=R}=X ⁻¹' sphere (0:E3) R:=by ext p;exact mem_sphere_zero_iff_norm.symm
    rw [sub]
    exact proper.isCompact_preimage (isCompact_sphere _ _)
  have track(C:Set T)(label:C∈range (connectedComponent:T→Set T)):∀ᶠ R in atTop,C∈seen R:=by
    obtain ⟨p,rfl⟩:=label
    obtain ⟨e,pr⟩:=line p
    filter_upwards [eventually_gt_atTop ‖X (e 0).val‖] with R room
    obtain ⟨⟨t,_,rad⟩,_⟩:=both_tails_of_a_proper_physical_line_cross_each_strictly_larger_sphere _ pr 0 room
    exact ⟨(e t).val,rad,(connectedComponent_eq (e t).property).symm⟩
  refine ⟨fin,tendsto_atTop.mpr ?_⟩
  intro m
  obtain ⟨Q,marks,fq,size⟩:=many.exists_subset_ncard_eq m
  filter_upwards [fq.eventually_all.mpr (fun C hC=>track C (marks hC))] with R covers
  exact size ▸ ncard_le_ncard (show Q⊆seen R from covers) (fin R)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_compact_set_meets_only_finitely_many_open_connected_components
#print axioms TwoAxisHelicoid.Paper.infinitely_many_proper_real_line_components_force_diverging_counts_on_every_sufficiently_large_exact_sphere
