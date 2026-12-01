import TwoAxisHelicoid.SmoothPlaneSectionCoordinates
import TwoAxisHelicoid.ImmersedProjectionGraphComponent
import TwoAxisHelicoid.PhysicalPlaneSectionEmbedding

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Function Metric Manifold Topology
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- A smooth projection section is spatially embedded and contains the
whole source component of a smaller physical ball. Neither conclusion
requires the original immersion to be globally embedded. -/
theorem smooth_immersed_graph_component
    {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    {V : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    {f : normalReferencePlane V → M} {p : M} {r ρ : ℝ}
    (positive : 0<ρ) (room : 2*ρ<r) (center : f 0=p)
    (smoothSection : ∀ u∈ball (0:normalReferencePlane V) r,
      ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f u)
    (right : ∀ u∈ball (0:normalReferencePlane V) r,
      (normalReferencePlane V).orthogonalProjectionOnto
        (coordinateToEuclidean (Y (f u)-Y p))=u) :
    IsEmbedding (fun u : ball (0:normalReferencePlane V) r => coordinateToEuclidean (Y (f u))) ∧
    connectedComponentIn {q | dist (coordinateToEuclidean (Y q))
      (coordinateToEuclidean (Y p))<ρ} p ⊆ f '' ball (0:normalReferencePlane V) (r/2) := by
  have continuous : ContinuousOn f (ball 0 r) :=
    fun u hu => (smoothSection u hu).continuousAt.continuousWithinAt
  have projection (u : normalReferencePlane V) (hu : u∈ball 0 r) :
      (normalReferencePlane V).orthogonalProjectionOnto
        (coordinateToEuclidean (Y (f u))-coordinateToEuclidean (Y p))=u := by
    simpa only [map_sub] using right u hu
  have embedding := physical_plane_section_embedding
    ((coordinateToEuclidean.continuous.comp smooth.continuous).comp_continuousOn continuous)
    projection
  refine ⟨embedding,immersed_projection_graph_component positive room center continuous ?_ projection⟩
  intro U openU subset
  exact smooth_plane_section_open_image smooth unit openU
    (fun u hu => smoothSection u (subset hu)) (fun u hu => projection u (subset hu))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.smooth_immersed_graph_component
