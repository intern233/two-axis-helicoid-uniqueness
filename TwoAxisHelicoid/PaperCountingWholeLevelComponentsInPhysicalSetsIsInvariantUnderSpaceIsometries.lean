import TwoAxisHelicoid.PaperOriginalHolomorphicEndChartsAndPhysicalHeightsTransportThroughEveryOrthogonalCoordinateChange
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homeomorph.Lemmas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology
/-- Count components in the topology of the entire level set, even when only
their visits to a prescribed subset are being counted. -/
theorem a_homeomorphism_preserves_the_number_of_distinct_global_components_seen_in_a_set
    {A B:Type*}[TopologicalSpace A][TopologicalSpace B](e:A≃ₜB)(S:Set A):
    (connectedComponent '' (e '' S)).ncard=(connectedComponent '' S).ncard:=by
  have mapped(x:A):e '' connectedComponent x=connectedComponent (e x):=by
    apply (e.continuous.image_connectedComponent_subset x).antisymm
    intro y hy
    refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
    have back:=e.symm.continuous.image_connectedComponent_subset (e x) (mem_image_of_mem e.symm hy)
    simpa only [e.symm_apply_apply] using back
  have eq:connectedComponent '' (e '' S)=Set.image e '' (connectedComponent '' S):=by
    rw [image_image,image_image]
    exact image_congr (fun x _=>(mapped x).symm)
  rw [eq,ncard_image_of_injective _ e.injective.image_injective]
/-- Carry the exact physical level space, including its topology, through an
orthogonal change of coordinates. -/
theorem the_original_directional_level_and_the_normalized_horizontal_level_are_actual_homeomorphic_spaces
    (M:Set E3)(R:E3≃ₗᵢ[ℝ]E3)(k:Fin 3)(slot:∀v:E3,(R v) 2=v k)(c:ℝ):
    let P:=R '' M
    let A:={p:M|(p:E3) k=c}
    let B:={q:P|(q:E3) 2=c}
    ∃e:A≃ₜB,∀x:A,((e x).val:E3)=R (x.val:E3):=by
  intro P A B
  let j:M≃ₜP:=R.toHomeomorph.image M
  have eq:j '' A=B:=by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (slot _).trans hp
    · intro hq
      refine ⟨j.symm q,?_,j.apply_symm_apply q⟩
      have pt:(R (j.symm q:E3))=(q:E3):=congrArg Subtype.val (j.apply_symm_apply q)
      exact (slot (j.symm q)).symm.trans ((congrArg (fun y:E3=>y 2) pt).trans hq)
  exact ⟨(j.image A).trans (Homeomorph.setCongr eq),fun _=>rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_homeomorphism_preserves_the_number_of_distinct_global_components_seen_in_a_set
#print axioms TwoAxisHelicoid.Paper.the_original_directional_level_and_the_normalized_horizontal_level_are_actual_homeomorphic_spaces
