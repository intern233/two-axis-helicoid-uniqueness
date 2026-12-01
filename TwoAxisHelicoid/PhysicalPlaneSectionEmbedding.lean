import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism
import Mathlib.Topology.Maps.Basic

namespace TwoAxisHelicoid
open Set Function Metric Topology

/-- A continuous actual section of the orthogonal projection is an
embedded spatial graph on its domain. The original immersion need not
be embedded. -/
theorem physical_plane_section_embedding {V c : SurfaceEuclideanSpace}
    {X : normalReferencePlane V → SurfaceEuclideanSpace}
    {U : Set (normalReferencePlane V)} (continuous : ContinuousOn X U)
    (right : ∀ u∈U,(normalReferencePlane V).orthogonalProjectionOnto (X u-c)=u) :
    IsEmbedding (fun u : U => X u) := by
  let P := fun x : SurfaceEuclideanSpace => (normalReferencePlane V).orthogonalProjectionOnto (x-c)
  have continuousP : Continuous P :=
    (normalReferencePlane V).orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)
  have equal : (P ∘ (fun u : U => X u))=(Subtype.val : U → normalReferencePlane V) := by
    funext u
    exact right u u.property
  apply IsEmbedding.of_comp continuous.domRestrict continuousP
  change IsEmbedding (P ∘ (fun u : U => X u))
  rw [equal]
  exact IsEmbedding.subtypeVal

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_plane_section_embedding
