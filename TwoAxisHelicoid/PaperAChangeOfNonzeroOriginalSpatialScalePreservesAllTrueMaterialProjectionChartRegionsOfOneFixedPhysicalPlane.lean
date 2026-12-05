import TwoAxisHelicoid.PaperWhileOneReferencePlaneTracksThePhysicalCentralPlanesEveryOriginalMaterialRowOverItsUnitCylinderCanAdvanceByAnySmallRadialIncrementWithHeightCostProportionalToTheActualIncrement

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

theorem a_nonzero_spatial_dilation_preserves_actual_original_projection_chart_regularity
    {M:Type*}[TopologicalSpace M](Q Q':M→ℂ){r:ℝ}(rp:r≠0)(same:∀p,Q' p=r • Q p):
    OriginalProjectionChartRegion Q ⊆ OriginalProjectionChartRegion Q':=by
  rintro p ⟨e,ep,law⟩
  let g:ℂ≃ₜℂ:=Homeomorph.smulOfNeZero r rp
  refine ⟨e.transHomeomorph g,ep,?_⟩
  intro z hz
  change Q' z=r • e z
  rw [same,law hz]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_spatial_dilation_preserves_actual_original_projection_chart_regularity
