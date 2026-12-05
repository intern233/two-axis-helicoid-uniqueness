import TwoAxisHelicoid.PaperARealMaterialNodalComponentRetainsTheFullAngularLipschitzEstimateWhenClippedToZero
import TwoAxisHelicoid.PaperAnyLinearPhysicalHeightObeysTheMinimumPrincipleOnActualCompactPieces
noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Removing the complement of an open nodal component from a compact
embedded rectangle preserves the ambient interior at every interior
rectangle point of that component. -/
theorem compact_nodal_restriction_of_an_injective_sheet_preserves_interior
    {D M:Type*}[TopologicalSpace D][TopologicalSpace M][T2Space M]
    {G:D→M}{P C:Set D}(cont:ContinuousOn G P)(inj:InjOn G P)(compact:IsCompact P)(op:IsOpen C)
    {z:D}(inP:z∈P)(inC:z∈C)(internal:G z∈interior (G '' P)):
    G z∈interior (G '' (P ∩ closure C)):=by
  let bad:=G '' (P\C)
  have cp:IsCompact bad:=(compact.diff op).image_of_continuousOn (cont.mono sdiff_subset)
  have out:G z∉bad:=by
    rintro ⟨x,hx,eq⟩
    exact hx.2 (inj hx.1 inP eq ▸ inC)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp internal) (cp.isClosed.isOpen_compl.mem_nhds out))
  rintro _ ⟨⟨v,hv,rfl⟩,nv⟩
  by_cases vC:v∈C
  · exact ⟨v,⟨hv,subset_closure vC⟩,rfl⟩
  · exact (nv ⟨v,⟨hv,vC⟩,rfl⟩).elim

/-- Nonconstant affine coordinates obey the compact minimum principle
without a separate artificial anchor; a genuine boundary point provides
one on a nonempty proper compact material piece. -/
theorem every_proper_compact_material_piece_obeys_the_unanchored_affine_minimum_principle
    (s:PaperSurface)(h:E3→L[ℝ]ℝ){K:Set s.carrier}(hk:IsCompact K)(proper:K≠univ)
    {b:ℝ}(bd:∀p∈K,p∉interior K→b≤h (coordinateToEuclidean (s.position p))):
    ∀p∈K,b≤h (coordinateToEuclidean (s.position p)):=by
  intro p hp
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier:=s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  obtain ⟨q,hq⟩:=nonempty_frontier_iff.mpr (show K.Nonempty ∧ K≠univ from ⟨⟨p,hp⟩,proper⟩)
  rw [frontier,hk.isClosed.closure_eq] at hq
  exact every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary s h hk ⟨q,hq.1,bd q hq.1 hq.2⟩ bd p hp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_nodal_restriction_of_an_injective_sheet_preserves_interior
#print axioms TwoAxisHelicoid.Paper.every_proper_compact_material_piece_obeys_the_unanchored_affine_minimum_principle
