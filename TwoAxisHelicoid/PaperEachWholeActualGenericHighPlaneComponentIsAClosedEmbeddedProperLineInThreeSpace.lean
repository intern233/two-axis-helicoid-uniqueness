import TwoAxisHelicoid.PaperActualOriginalHighHeightArms
import TwoAxisHelicoid.PaperAnEssentialActualHeightDifferentialHasInfinitelyManyGlobalComponentsInEveryGenericHighPhysicalPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- In the actual physical subspace, the whole connected component of
every generic high plane section is a single proper embedded real line.
The homeomorphism below is onto the component, and its evaluation is
proper as a map all the way into ambient Euclidean three-space. -/
theorem the_whole_component_of_each_actual_generic_high_horizontal_plane_section_is_a_properly_embedded_real_line
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M):
    ∃B:Set ℝ,B.Countable ∧ ∃D:ℝ,∀c:ℝ,D < |c|→c∉B→
    let L:={p:M|(p:E3) 2=c}
    ∀p:L,∃e:ℝ≃ₜconnectedComponent p,IsClosedEmbedding (fun t=>( (e t).val.val:E3)) ∧
      IsProperMap (fun t=>((e t).val.val:E3)):=by
  obtain ⟨s,hs⟩:=raw
  let X:=coordinateToEuclidean ∘ s.position
  have ei:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=ei.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have im:IsClosed M:=hs ▸ ei.isClosed_range
  let F:HelicoidSpatialFrame:=⟨ContinuousLinearEquiv.refl ℝ _,fun _ _=>rfl,0⟩
  let h:=fun q:s.carrier=>F.homeo (s.position q) 2
  have realq(q:s.carrier):h q=(j q:E3) 2:=by change 0+s.position q 2=s.position q 2; simp
  obtain ⟨W,_,B,ct,D,high⟩:=s.generic_high_actual_levels_supply_BB_arms F
  refine ⟨B,ct,D,?_⟩
  intro c big cb L p
  let A:=h ⁻¹' {c}
  let k:A ≃ₜL:=j.subtype (fun q=>by change h q=c ↔ (j q:E3) 2=c;rw [realq])
  let q:=k.symm p
  have inv:k q=p:=k.apply_symm_apply p
  let C:=connectedComponent q
  let T:=connectedComponent p
  have eq(z:A):z∈C ↔ k z∈T:=by
    constructor
    · intro hz
      change k z∈connectedComponent p
      rw [←inv]
      exact k.continuous.mapsTo_connectedComponent q hz
    · intro hz
      have back:=k.symm.continuous.mapsTo_connectedComponent p hz
      simpa only [Homeomorph.symm_apply_apply] using back
  let f:C ≃ₜT:=k.subtype eq
  obtain ⟨_,_,e,_,_⟩:=(high c big cb).2 q
  let tr:=e.trans f
  have cl:IsClosed L:=isClosed_singleton.preimage ((_root_.PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
  have embed:IsClosedEmbedding (fun t=>((tr t).val.val:E3)):=
    im.isClosedEmbedding_subtypeVal.comp (cl.isClosedEmbedding_subtypeVal.comp (isClosed_connectedComponent.isClosedEmbedding_subtypeVal.comp tr.isClosedEmbedding))
  exact ⟨tr,embed,embed.isProperMap⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_whole_component_of_each_actual_generic_high_horizontal_plane_section_is_a_properly_embedded_real_line
