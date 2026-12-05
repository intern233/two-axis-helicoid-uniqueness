import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.LocalExtr
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology

/-- In a connected sublevel continuum that contains a strictly lower point,
a same-level support minimum cannot persist throughout its component. There
is a nonminimum on the top level approached by support minima on that level. -/
theorem connected_sublevel_carries_a_boundary_point_of_its_same_level_minima
    {X:Type*}[TopologicalSpace X]{L K:Set X}(con:IsPreconnected K)(sub:K⊆L)
    {f:X→ℝ}(ct:Continuous f){c:ℝ}(le:∀x∈K,f x≤c)
    {x w:X}(xk:x∈K)(xe:f x=c)(xm:IsLocalMinOn f L x)(wk:w∈K)(wl:f w<c):
    ∃y∈K,f y=c ∧ ¬IsLocalMinOn f L y ∧ y∈closure {z|z∈K ∧ f z=c ∧ IsLocalMinOn f L z}:=by
  let _ : PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.mp con
  let B:Set K:={y|f y=c ∧ IsLocalMinOn f L (y:X)}
  have op:IsOpen B:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨eq,minimum⟩
    have atY:∀ᶠ z in 𝓝 (y:X),z∈L→f y≤f z:=eventually_nhdsWithin_iff.mp minimum
    obtain ⟨W,less,ow,yw⟩:=mem_nhds_iff.mp atY
    apply Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds (ow.mem_nhds yw))
    intro v inside
    have lower:c≤f v:=eq ▸ less inside (sub v.property)
    have same:f v=c:=le_antisymm (le v v.property) lower
    refine ⟨same,eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [ow.mem_nhds inside] with z zw zl
    rw [same,←eq]
    exact less zw zl
  have existsB:B.Nonempty:=⟨⟨x,xk⟩,xe,xm⟩
  have missing:B≠univ:=by
    intro all
    have mem:(⟨w,wk⟩:K)∈B:=all ▸ mem_univ _
    exact wl.ne mem.1
  obtain ⟨y,bound⟩:=nonempty_frontier_iff.mpr ⟨existsB,missing⟩
  have eq:f (y:X)=c:=closure_minimal (t:={v:K|f (v:X)=c}) (fun v hv=>hv.1)
    (isClosed_eq (ct.comp continuous_subtype_val) continuous_const) bound.1
  have outside:y∉B:=by rw [←op.interior_eq];exact bound.2
  refine ⟨y,y.property,eq,(fun h=>outside ⟨eq,h⟩),?_⟩
  apply closure_mono _ (mem_closure_image continuous_subtype_val.continuousAt bound.1)
  rintro _ ⟨b,bb,rfl⟩
  exact ⟨b.property,bb⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.connected_sublevel_carries_a_boundary_point_of_its_same_level_minima
