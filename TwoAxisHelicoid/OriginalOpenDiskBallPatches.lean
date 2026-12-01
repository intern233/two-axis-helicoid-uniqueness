import TwoAxisHelicoid.OriginalTransverseEndDisks
import TwoAxisHelicoid.RegularBoundaryConnectedTails
import TwoAxisHelicoid.BoundedOneEndedPlaneDisk

namespace TwoAxisHelicoid
open Set Metric Topology
open scoped RealInnerProductSpace

/-- The open interiors of all sufficiently distant transverse cutting balls
are disks, independently of a planar Jordan--Schoenflies theorem. The
homeomorphism concerns the actual connected patch of the original surface. -/
theorem distant_transverse_ball_components_are_open_disks (s : OriginalSmoothHelicoid)
    (R : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) {r : ℝ} (rp : 0<r) :
    let Y := R ∘ s.position
    let X := coordinateToEuclidean ∘ Y
    ∃ T : ℝ, ∀ c : SurfaceEuclideanSpace, T≤‖c‖ →
      (∀ q : s.carrier, dist (X q) c=r → ∃ a : s.carrier, q∈(chartAt ℂ a).source ∧
        ∃ v : ℂ, ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),c-X q⟫≠0) →
      ∀ p : s.carrier, X p∈ball c r →
        let V := connectedComponentIn (X ⁻¹' ball c r) p
        HasConnectedCompactTails V ∧ Nonempty (V ≃ₜ complexUnitDisk) := by
  intro Y X
  let _ : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  let _ : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  have proper : IsProperMap X := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp
    (R.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding)).isProperMap
  obtain ⟨j,T,ej,_,cuts⟩ := original_far_ball_components_are_planar s R r
  refine ⟨T,?_⟩
  intro c far transverse p inside V
  obtain ⟨W,ow,cw,kw,outside,image⟩ := cuts c far p inside
  have regular := original_regular_sphere_component_charts s R c rp transverse p
  have ov : IsOpen V := (isOpen_ball.preimage proper.continuous).connectedComponentIn
  have ck := proper.isCompact_preimage (isCompact_closedBall c r)
  have kv : IsCompact (closure V) := ck.of_isClosed_subset isClosed_closure (closure_minimal
    ((connectedComponentIn_subset (X ⁻¹' ball c r) p).trans (preimage_mono ball_subset_closedBall)) ck.isClosed)
  have properW : W≠univ := fun eq => noncompact_univ ℂ (by simpa only [eq,closure_univ] using kw)
  have conn : IsConnected (frontier W) := ⟨nonempty_frontier_iff.mpr ⟨cw.nonempty,properW⟩,
    connected_open_plane_frontier ow cw.isPreconnected (plane_complement_of_spherical_complement ow kw outside)⟩
  let i := (OnePoint.some : s.carrier → OnePoint s.carrier)
  have ei : IsEmbedding i := OnePoint.isOpenEmbedding_coe.isEmbedding
  obtain ⟨_,F,_⟩ := compact_chart_patch_correspondence ej.isEmbedding ei ow ov kw kv image
  let _ : ConnectedSpace (frontier W) := isConnected_iff_connectedSpace.mp conn
  let _ : ConnectedSpace (frontier V) := F.surjective.connectedSpace F.continuous
  have front : IsPreconnected (frontier V) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have tails := domain_connected_tails_of_boundary_sides ov kv front (by
    intro q h G og qg
    obtain ⟨e,hq,_,side,_,_⟩ := regular q h
    exact boundary_half_plane_has_connected_sides e hq side og qg)
  let h := ((ej.isEmbedding.homeomorphImage W).trans (Homeomorph.setCongr image)).trans (ei.homeomorphImage V).symm
  obtain ⟨D⟩ := bounded_one_ended_plane_open_disk ow cw (kw.isBounded.subset subset_closure)
    (connected_compact_tails_homeomorph h.symm tails)
  exact ⟨tails,⟨h.symm.trans D⟩⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.distant_transverse_ball_components_are_open_disks
