import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.Ultrafilter.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology BigOperators

/-- A fixed compact parameter window covered by local single-label
charts has a uniform finite count of actual labels for approximants,
even when individual labels and the index of the approximant vary. -/
theorem compact_single_label_neighborhoods_uniformly_bound_the_number_of_material_labels
    {ι W C:Type*}[TopologicalSpace W](l:Filter ι)(K:Set W)(ck:IsCompact K)
    (hit:ι→C→W→Prop)
    (single:∀p∈K,∃V:Set W,IsOpen V ∧ p∈V ∧
      ∀ᶠ i in l,∀u∈V,∀v∈V,∀b d:C,hit i b u→hit i d v→b=d):
    ∃n:ℕ,∀ᶠ i in l,let labs:={b:C|∃z∈K,hit i b z}; labs.Finite ∧ labs.ncard≤n:=by
  classical
  choose V opened bel one using fun p:K=>single p p.property
  obtain ⟨s,covers⟩:=ck.elim_finite_subcover V opened (fun p pk=>mem_iUnion.mpr ⟨⟨p,pk⟩,bel _⟩)
  refine ⟨s.card,?_⟩
  filter_upwards [s.eventually_all.mpr (fun p _=>one p)] with i good
  let E:=fun p:K=>{b:C|∃z∈V p,hit i b z}
  have ss(p:K)(hp:p∈s):(E p).Subsingleton:=by
    rintro b ⟨u,uv,ub⟩ d ⟨v,vv,vd⟩
    exact good p hp u uv v vv b d ub vd
  have total:(⋃p∈s,E p).Finite:=s.finite_toSet.biUnion (fun p hp=>(ss p hp).finite)
  have sub:{b:C|∃z∈K,hit i b z}⊆⋃p∈s,E p:=by
    rintro b ⟨z,zk,zh⟩
    obtain ⟨p,pp⟩:=mem_iUnion.mp (covers zk)
    obtain ⟨ps,pz⟩:=mem_iUnion.mp pp
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨ps,z,pz,zh⟩⟩
  refine ⟨total.subset sub,(ncard_le_ncard sub total).trans ((s.set_ncard_biUnion_le E).trans ?_)⟩
  exact (Finset.sum_le_sum (g:=fun _=>1) (fun p hp=>(ncard_le_one (ss p hp).finite).mpr (ss p hp))).trans_eq (by simp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_single_label_neighborhoods_uniformly_bound_the_number_of_material_labels
