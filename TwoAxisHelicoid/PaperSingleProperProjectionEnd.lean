import TwoAxisHelicoid.PaperOriginalTransverseProjectionProper
import TwoAxisHelicoid.PaperConnectedProperProjectionExterior
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology ContDiff RealInnerProductSpace Manifold
theorem plane_projection_and_height_separate_points {n:E3} (un:‖n‖=1) {v w:E3}
    (plane:concentrationPlaneProjection un v=concentrationPlaneProjection un w)
    (height:inner ℝ v n=inner ℝ w n):v=w:=by
  let E:=normalReferencePlaneCoordinates un
  have proj:((normalReferencePlane n).orthogonalProjectionOnto v:E3)=((normalReferencePlane n).orthogonalProjectionOnto w:E3):=
    congrArg Subtype.val (E.symm.injective plane)
  rw [normalReferencePlane_projection un,normalReferencePlane_projection un,fixedNormalProjection_apply,fixedNormalProjection_apply] at proj
  change v-inner ℝ v n • n=w-inner ℝ w n • n at proj
  rw [height] at proj
  exact sub_left_injective proj
theorem original_uniformly_transverse_projection_outside_disk_injective
    (s:PaperSurface) {N:E3→E3} (normal:IsGeometricUnitNormalField s.image N)
    {n:E3} (un:‖n‖=1) {R δ:ℝ} (dp:0<δ)
    (angle:∀p:s.carrier,R<‖coordinateToEuclidean (s.position p)‖→δ≤|inner ℝ n (N (coordinateToEuclidean (s.position p)))|):
    let X:=coordinateToEuclidean ∘ s.position
    let G:=concentrationPlaneProjection un ∘ X
    InjOn G {p|max R 0<‖G p‖}:=by
  intro X G
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  obtain ⟨proper,loc,_⟩:=original_uniformly_transverse_projection_is_proper s normal un dp angle
  have cl:IsClosedEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  apply proper_projection_one_ended_exterior_injective
    (homeomorphic_punctured_surface_connected_tails (0:PeriodTorus s.modelTorus) s.topologicalType) G proper (le_max_right _ _)
    (loc.mono (fun q (h:max R 0<‖G q‖)=>lt_of_le_of_lt (le_max_left R 0) (h.trans_le ((concentrationPlaneProjection_properties un).2.2.1 (X q)))))
    (fun p=>inner ℝ (X p) n) (cl.continuous.inner continuous_const)
  exact fun _ _ eq ht=>cl.injective (plane_projection_and_height_separate_points un eq ht)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_uniformly_transverse_projection_outside_disk_injective

