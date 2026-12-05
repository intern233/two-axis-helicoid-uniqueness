import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.LocalExtr
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology

/-- In a connected sublevel continuum that contains a strictly lower point,
a relatively open family of top-level support minima has a boundary on the same level.
The family may restrict to a single regular sheet. -/
theorem connected_sublevel_carries_a_boundary_point_of_an_open_family_of_top_minima
    {X:Type*}[TopologicalSpace X]{L K:Set X}(con:IsPreconnected K)(sub:K⊆L)
    {f:X→ℝ}(ct:Continuous f){c:ℝ}(le:∀x∈K,f x≤c)
    {P:X→Prop}(keep:∀y∈K,P y→∀ᶠ z in 𝓝 y,z∈K→P z)
    {x w:X}(xk:x∈K)(px:P x)(xe:f x=c)(xm:IsLocalMinOn f L x)(wk:w∈K)(wl:f w<c):
    ∃y∈K,f y=c ∧ ¬(P y ∧ IsLocalMinOn f L y) ∧ y∈closure {z|z∈K ∧ f z=c ∧ P z ∧ IsLocalMinOn f L z}:=by
  let _ : PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.mp con
  let B:Set K:={y|f y=c ∧ P y ∧ IsLocalMinOn f L (y:X)}
  have op:IsOpen B:=by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨eq,py,minimum⟩
    have atY:∀ᶠ z in 𝓝 (y:X),z∈L→f y≤f z:=eventually_nhdsWithin_iff.mp minimum
    obtain ⟨W,less,ow,yw⟩:=mem_nhds_iff.mp atY
    have persist:∀ᶠ v:K in 𝓝 y,P (v:X):=(continuous_subtype_val.continuousAt.eventually (keep y y.property py)).mono (fun v h=>h v.property)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (ow.mem_nhds yw), persist] with v inside pv
    have lower:c≤f v:=eq ▸ less inside (sub v.property)
    have same:f v=c:=le_antisymm (le v v.property) lower
    refine ⟨same,pv,eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [ow.mem_nhds inside] with z zw zl
    rw [same,←eq]
    exact less zw zl
  have existsB:B.Nonempty:=⟨⟨x,xk⟩,xe,px,xm⟩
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
#print axioms TwoAxisHelicoid.Paper.connected_sublevel_carries_a_boundary_point_of_an_open_family_of_top_minima
