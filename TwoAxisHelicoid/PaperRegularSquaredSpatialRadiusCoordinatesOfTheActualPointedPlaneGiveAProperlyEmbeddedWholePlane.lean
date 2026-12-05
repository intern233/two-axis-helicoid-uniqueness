import TwoAxisHelicoid.PaperEveryProperGeodesicPlaneCoverOfItsSpatialMinimalSupportHasOnlyOneSheetAsSoonAsItsActualRegularSphereSectionsAreLocallyCurves
import TwoAxisHelicoid.PaperEveryNonzeroSingularityFromEveryMaterialSequenceHasAnEntireNonflatPointedMinimalSupportProperlyCoveredByThePlaneWithCofinalRegularCompactSections
import TwoAxisHelicoid.RegularHeightComponentObstruction
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- All geometry here is measured in the same spatial image, with the original
geodesic parameters and the genuine level curves of their physical radius. -/
theorem CenteredOriginalPlaneCharts.closed_embedding_of_entire_geodesic_plane
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(bp:∀i,0<b i)(proper:IsProperMap F):
    Topology.IsClosedEmbedding F:=by
  apply a_proper_parameter_plane_covering_its_spatial_support_is_a_closed_embedding_from_cofinal_actual_regular_radial_sections F proper (A.proper_covering_of_whole_range bp proper).2.2.1
  intro B
  obtain ⟨r,ir,_,chart⟩:=A.every_positive_radius_interval_has_a_regular_compact_physical_section proper (show (abs B + 1) < (abs B + 2) by linarith)
  have rp:0<r:=by linarith [ir.1,abs_nonneg B]
  refine ⟨r^2,by nlinarith [ir.1,le_abs_self B,sq_nonneg (r-1)],?_⟩
  intro x
  have hx:‖F x‖=r:=(sq_eq_sq₀ (norm_nonneg _) rp.le).mp x.property
  obtain ⟨e,src,coord⟩:=chart x hx
  let t:ℂ≃ₜ(ℝ×ℝ):=Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ)
  let k:=e.trans t.toOpenPartialHomeomorph
  apply chart_on_regular_height_slice (h:=fun z:ℂ=>‖F z‖^2) (v:=r^2) x k ⟨src,mem_univ _⟩
  intro w hw
  have h:=coord (k.symm w) (k.map_target hw).1
  have eq:=k.right_inv hw
  exact h.symm.trans (congrArg Prod.snd eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.closed_embedding_of_entire_geodesic_plane
