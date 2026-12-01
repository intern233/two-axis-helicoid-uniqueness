import TwoAxisHelicoid.OriginalOpenDiskBallPatches
import TwoAxisHelicoid.PhysicalMinimalSimilarity
import TwoAxisHelicoid.MinimalBallComponentInterior
import TwoAxisHelicoid.OpenDiskPlaneParameter

namespace TwoAxisHelicoid
open Complex Set Metric Topology
open scoped Topology RealInnerProductSpace

/-- The original smooth surface supplies the actual compact disk
patch and its global plane parameter for all distant transverse
balls. Its closure, boundary sphere, and interior are identified in
the original carrier; no disk or conformal parameter is postulated. -/
theorem original_transverse_ball_plane_parameters (s : OriginalSmoothHelicoid)
    {r : ℝ} (positive : 0<r) :
    let Y := centeredHelicoidNormalization s.axes.pitch_ne ∘ s.position
    let X := coordinateToEuclidean ∘ Y
    ∃ T : ℝ, ∀ c : SurfaceEuclideanSpace, T≤‖c‖ →
      (∀ q : s.carrier, dist (X q) c=r → ∃ a : s.carrier, q∈(chartAt ℂ a).source ∧
        ∃ v : ℂ, ⟪coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),c-X q⟫≠0) →
      ∀ p : s.carrier, X p∈ball c r →
        let V := connectedComponentIn (X ⁻¹' ball c r) p
        IsCompact (closure V) ∧
          (∀ q∈frontier V, X q∈sphere c r) ∧
          ∃ χ : Schoenflies.Plane → s.carrier, IsOpenEmbedding χ ∧
            range χ=V ∧ range χ=interior (closure V) := by
  intro Y X
  let : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
  let : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  let : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  let R := centeredHelicoidNormalization s.axes.pitch_ne
  obtain ⟨embedding,regular,minimal⟩ := physical_frame_regular_minimal s
  have proper : IsProperMap X :=
    (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp embedding).isProperMap
  obtain ⟨T,cuts⟩ := distant_transverse_ball_components_are_open_disks s R positive
  refine ⟨T,?_⟩
  intro c far transverse p inside V
  obtain ⟨_,⟨disk⟩⟩ := cuts c far transverse p inside
  have openV : IsOpen V := (isOpen_ball.preimage proper.continuous).connectedComponentIn
  have compactBall := proper.isCompact_preimage (isCompact_closedBall c r)
  have subset : closure V⊆X ⁻¹' closedBall c r := closure_minimal
    ((connectedComponentIn_subset (X ⁻¹' ball c r) p).trans (preimage_mono ball_subset_closedBall))
    compactBall.isClosed
  have compact : IsCompact (closure V) := compactBall.of_isClosed_subset isClosed_closure subset
  obtain ⟨χ,parameter,image⟩ := open_disk_plane_parameter openV disk
  have interior : interior (closure V)=V :=
    minimal_ball_component_interior_closure embedding.continuous regular minimal c r p
  refine ⟨compact,?_,χ,parameter,image,image.trans interior.symm⟩
  intro q hq
  exact component_frontier_lies_on_level (proper.continuous.dist continuous_const) hq

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.original_transverse_ball_plane_parameters
