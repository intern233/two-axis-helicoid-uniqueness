import Mathlib.Topology.Path
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
/-- Restriction at the first threshold hit, preserving the entire original
path image and all earlier radial bounds. -/
theorem a_material_path_reaching_a_continuous_radial_threshold_has_a_whole_initial_arc_inside_the_threshold_with_endpoint_exactly_on_it
    {M:Type*}[TopologicalSpace M]{p q:M}(γ:Path p q)(f:M→ℝ)(fc:Continuous f)
    {R:ℝ}(start:f p<R)(finish:R≤f q):
    ∃z:M,∃β:Path p z,f z=R ∧ range β⊆range γ ∧ ∀t:unitInterval,f (β t)≤R:=by
  let h:=f ∘ γ
  have hc:Continuous h:=fc.comp γ.continuous
  have lo:h 0<R:=by simpa only [h,comp_apply,Path.source] using start
  have hi:R≤h 1:=by simpa only [h,comp_apply,Path.target] using finish
  obtain ⟨k,hk⟩:=intermediate_value_univ (f:=h) 0 1 hc (show R∈Icc (h 0) (h 1) from ⟨lo.le,hi⟩)
  let T:=h ⁻¹' {R}
  have compact:IsCompact T:=(isClosed_singleton.preimage hc).isCompact
  obtain ⟨j,hj,minimum⟩:=compact.exists_isMinOn (show T.Nonempty from ⟨k,hk⟩) (continuous_id.continuousOn : ContinuousOn id T)
  have kept(t:unitInterval)(tj:t≤j):h t≤R:=by
    by_contra! above
    obtain ⟨u,hu,hit⟩:=intermediate_value_Icc (show (0:unitInterval)≤t from zero_le) hc.continuousOn (show R∈Icc (h 0) (h t) from ⟨lo.le,above.le⟩)
    have ju:j≤u:=minimum (show u∈T from hit)
    have same:t=j:=le_antisymm tj (ju.trans hu.2)
    rw [same,show h j=R from hj] at above
    exact (lt_irrefl R) above
  let β:Path p (γ j):=⟨⟨fun t=>γ (t*j),γ.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)⟩,by simp,by simp⟩
  exact ⟨γ j,β,hj,by rintro _ ⟨t,rfl⟩;exact mem_range_self (t*j),fun t=>kept _ unitInterval.mul_le_right⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_material_path_reaching_a_continuous_radial_threshold_has_a_whole_initial_arc_inside_the_threshold_with_endpoint_exactly_on_it
