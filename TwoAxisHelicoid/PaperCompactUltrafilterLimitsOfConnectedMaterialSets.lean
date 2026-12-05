import TwoAxisHelicoid.PaperConnectedSupportCompactLimit
import Mathlib.Order.Filter.Ultrafilter.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

/-- Spatial points persistently met by material subsets on the same
ultrafilter as the original analytic surface blowdown. -/
def materialSetTrace {I E:Type*}[TopologicalSpace E](l:Ultrafilter I)(T:I→Set E):Set E:=
  {x|∀U∈𝓝 x,∀ᶠ i in (l:Filter I),(T i∩U).Nonempty}

theorem materialSetTrace_closed {I E:Type*}[TopologicalSpace E](l:Ultrafilter I)(T:I→Set E):
    IsClosed (materialSetTrace l T):=by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x miss
  change ¬∀U∈𝓝 x,∀ᶠ i in (l:Filter I),(T i∩U).Nonempty at miss
  simp only [not_forall] at miss
  obtain ⟨U,nb,avoid⟩:=miss
  refine Filter.mem_of_superset (interior_mem_nhds.mpr nb) (fun y hy trace=>avoid (trace U (mem_interior_iff_mem_nhds.mp hy)))

theorem materialSetTrace_contains_marked_limit {I E:Type*}[TopologicalSpace E]{l:Ultrafilter I}{T:I→Set E}{z:I→E}{x:E}
    (present:∀ᶠ i in (l:Filter I),z i∈T i)(converges:Tendsto z (l:Filter I) (𝓝 x)):x∈materialSetTrace l T:=by
  intro U nb
  filter_upwards [present,converges.eventually nb] with i there near
  exact ⟨z i,there,near⟩

theorem actual_material_sets_eventually_avoid_compact_off_trace {I E:Type*}[TopologicalSpace E]
    (l:Ultrafilter I)(T:I→Set E){K:Set E}(compact:IsCompact K)(dis:Disjoint (materialSetTrace l T) K):
    ∀ᶠ i in (l:Filter I),Disjoint (T i) K:=by
  classical
  rcases l.em (fun i=>(T i∩K).Nonempty) with hits|miss
  · obtain ⟨j,hj⟩:=hits.exists
    let z:=fun i=>if h:(T i∩K).Nonempty then h.choose else hj.choose
    have both:∀ᶠ i in (l:Filter I),z i∈T i∩K:=hits.mono (fun i hit=>by simpa only [z,dite_eq_left hit] using hit.choose_spec)
    obtain ⟨x,xk,cv⟩:=compact.ultrafilter_le_nhds' (l.map z) (show ∀ᶠ i in (l:Filter I),z i∈K from both.mono fun _ h=>h.2)
    exact (Set.disjoint_left.mp dis (materialSetTrace_contains_marked_limit (both.mono fun _ h=>h.1) cv) xk).elim
  · exact miss.mono (fun _ avoid=>Set.disjoint_left.mpr (fun q h k=>avoid ⟨q,h,k⟩))

/-- Compactly confined connected sets retain connectedness in their
own spatial trace, including when the parametrized arcs have no length
bound and curves from other material components approach the same point. -/
theorem materialSetTrace_preconnected_of_compact_confinement {I E:Type*}[TopologicalSpace E][T4Space E]
    (l:Ultrafilter I)(T:I→Set E){K:Set E}(compact:IsCompact K)
    (confined:∀ᶠ i in (l:Filter I),T i⊆K)(conn:∀ᶠ i in (l:Filter I),IsPreconnected (T i)):
    IsPreconnected (materialSetTrace l T):=by
  let A:=materialSetTrace l T
  have cl:IsClosed A:=materialSetTrace_closed l T
  apply isPreconnected_closed_iff.mpr
  intro B C cb cc cover hb hc
  by_contra empty
  have dis:Disjoint (A∩B) (A∩C):=Set.disjoint_left.mpr (fun y yb yc=>empty ⟨y,yb.1,yb.2,yc.2⟩)
  obtain ⟨U,V,uo,vo,ub,vc,separate⟩:=normal_separation (cl.inter cb) (cl.inter cc) dis
  have whole:A⊆U∪V:=fun y hy=>(cover hy).elim (fun h=>Or.inl (ub ⟨hy,h⟩)) (fun h=>Or.inr (vc ⟨hy,h⟩))
  have avoid:=actual_material_sets_eventually_avoid_compact_off_trace l T (compact.diff (uo.union vo))
    (Set.disjoint_left.mpr (fun y hy out=>out.2 (whole hy)))
  obtain ⟨x,ax,bx⟩:=hb
  obtain ⟨y,ay,cy⟩:=hc
  obtain ⟨i,k,safe,cn,first,⟨v,vin,vv⟩⟩:=(confined.and (avoid.and (conn.and
    ((ax U (uo.mem_nhds (ub ⟨ax,bx⟩))).and (ay V (vo.mem_nhds (vc ⟨ay,cy⟩))))))).exists
  have subset:T i⊆U∪V:=fun z atz=>by
    by_contra out
    exact Set.disjoint_left.mp safe atz ⟨k atz,out⟩
  exact Set.disjoint_left.mp separate (cn.subset_left_of_subset_union uo vo separate subset first vin) vv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.materialSetTrace_closed
#print axioms TwoAxisHelicoid.Paper.materialSetTrace_contains_marked_limit
#print axioms TwoAxisHelicoid.Paper.actual_material_sets_eventually_avoid_compact_off_trace
#print axioms TwoAxisHelicoid.Paper.materialSetTrace_preconnected_of_compact_confinement

