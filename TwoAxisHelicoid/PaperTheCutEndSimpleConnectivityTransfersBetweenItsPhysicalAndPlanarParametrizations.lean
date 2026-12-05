import TwoAxisHelicoid.PaperTrueEndDisksCutByOneCompleteAxisHaveSimplyConnectedComplementaryComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology

private noncomputable def surface_component_as_a_subtype_component
    {X:Type*}[TopologicalSpace X]{U:Set X}(p:U):connectedComponent p ≃ₜ connectedComponentIn U (p:X):=
  (IsEmbedding.subtypeVal.homeomorphImage (connectedComponent p)).trans (Homeomorph.setCongr (connectedComponentIn_eq_image p.property).symm)

/-- Transport the componentwise simple connectivity of the actual set
through the homeomorphism on the two open subsets, with components taken
in their respective ambient manifolds. -/
theorem a_homeomorphism_of_surface_regions_preserves_simple_connectivity_of_all_relative_components
    {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]{U:Set X}{V:Set Y}(h:U≃ₜV)
    (sc:∀x∈U,IsSimplyConnected (connectedComponentIn U x)):
    ∀y∈V,IsSimplyConnected (connectedComponentIn V y):=by
  intro y hy
  let p:U:=h.symm ⟨y,hy⟩
  have eqh:h p=⟨y,hy⟩:=h.apply_symm_apply _
  have image:h '' connectedComponent p=connectedComponent (⟨y,hy⟩:V):=by
    simpa only [connectedComponentIn_univ,image_univ_of_surjective h.surjective,eqh] using h.image_connectedComponentIn (s:=univ) (mem_univ p)
  let E:connectedComponentIn U (p:X) ≃ₜ connectedComponentIn V y:=
    (surface_component_as_a_subtype_component p).symm.trans (((h.isEmbedding.homeomorphImage (connectedComponent p)).trans
      (Homeomorph.setCongr image)).trans (surface_component_as_a_subtype_component (⟨y,hy⟩:V)))
  exact E.toHomotopyEquiv.simplyConnectedSpace_iff.mp (sc _ p.property)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_homeomorphism_of_surface_regions_preserves_simple_connectivity_of_all_relative_components
