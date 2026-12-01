import TwoAxisHelicoid.HelicoidThinBallSlabs
import TwoAxisHelicoid.OriginalIntrinsicBallDisks
import TwoAxisHelicoid.PhysicalMinimalSimilarity

namespace TwoAxisHelicoid
open Set Metric Topology
open scoped ContDiff Manifold RealInnerProductSpace

/-- Every far point of the original weak positional class has a nearby
center whose fixed-radius sphere is transverse and whose actual surface
slice lies in the prescribed thin slab. The scale is chosen before the
point, and is independent of the surface's curvature. -/
theorem original_exterior_regular_thin_balls
    (s : OriginalPositionallyAsymptoticHelicoid) {β : ℝ} (positive : 0<β) :
    let Y := centeredHelicoidNormalization s.axes.pitch_ne ∘ s.position
    let X := coordinateToEuclidean ∘ Y
    ∃ r B : ℝ, 0<r ∧ r≤1/100 ∧
      ∀ x∈range X, B≤‖x‖ → ∃ c a n : SurfaceEuclideanSpace,
        a∈euclideanHelicoidSet ∧ ‖n‖=1 ∧
        (∀ b∈euclideanHelicoidSet, |⟪b-a,n⟫|≤dist b a^2) ∧
        dist x c<r ∧ dist x c<r/50 ∧ dist c a<r^2 ∧
        (∀ y∈range X∩closedBall c (2*r),
          |⟪y-c,n⟫|≤β*r ∧ |⟪y-a,n⟫|≤β*r) ∧
        ∀ q : s.carrier, dist (X q) c=2*r →
          ∃ p : s.carrier, q∈(chartAt ℂ p).source ∧ ∃ v : ℂ,
            ⟪coordinateToEuclidean
              (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) q) v),c-X q⟫≠0 := by
  intro Y X
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have approach :=
    (reference_frame_positional_standard _ s.axes.pitch_ne s.approaches).continuousLinearEquiv E
  rw [← range_comp,← range_comp] at approach
  have ref : range (fun z : ℂ => coordinateToEuclidean (standardHelicoid z.re z.im))=
      euclideanHelicoidSet := by
    ext q
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.re,z.im,rfl⟩
    · rintro ⟨r,t,rfl⟩
      exact ⟨⟨r,t⟩,rfl⟩
  have asymptote : ApproachesSetAtInfinity (range X) euclideanHelicoidSet := ref ▸ approach
  obtain ⟨r,B,rp,small,balls⟩ := approaching_helicoid_fixed_scale_thin_balls asymptote positive
  let _ : SecondCountableTopology s.carrier := s.closedEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨_,regular,_⟩ := physical_frame_regular_minimal s.toOriginalSmoothHelicoid
  have dense := dense_regular_extrinsic_sphere_centers Y (chartAt ℂ)
    (mem_chart_source ℂ) regular (r := 2*r) (by positivity)
  refine ⟨r,B,rp,small,?_⟩
  intro x hx far
  obtain ⟨a,ah,n,unit,chord,_,control⟩ := balls x hx far
  obtain ⟨c,transverse,ca⟩ := dense.exists_mem_open isOpen_ball
    ⟨a,mem_ball_self (sq_pos_of_pos rp)⟩
  have close : dist c a<r^2 := mem_ball.mp ca
  obtain ⟨xc,veryNear,thin⟩ := control c close
  exact ⟨c,a,n,ah,unit,chord,xc,veryNear,close,thin,transverse⟩

/-- Actual compact disk patches of the original surface, at one fixed
scale, contained in arbitrarily thin slabs. The displayed homeomorphism
identifies the disk interior with the actual ball component; its boundary
lies on the same transverse cutting sphere. This theorem supplies the
geometric inputs for a future thin-disk estimate, and asserts neither
graphicality nor a curvature bound. -/
theorem original_exterior_thin_closed_disks
    (s : OriginalPositionallyAsymptoticHelicoid) {β : ℝ} (positive : 0<β) :
    let Y := centeredHelicoidNormalization s.axes.pitch_ne ∘ s.position
    let X := coordinateToEuclidean ∘ Y
    ∃ r B : ℝ, 0<r ∧ r≤1/100 ∧
      ∀ p : s.carrier, B≤‖X p‖ → ∃ c a n : SurfaceEuclideanSpace,
        a∈euclideanHelicoidSet ∧ ‖n‖=1 ∧
        (∀ b∈euclideanHelicoidSet, |⟪b-a,n⟫|≤dist b a^2) ∧
        dist (X p) c<r ∧ dist (X p) c<r/50 ∧ dist c a<r^2 ∧
        (∀ q : s.carrier, dist (X q) c=2*r →
          ∃ b : s.carrier, q∈(chartAt ℂ b).source ∧ ∃ v : ℂ,
            ⟪coordinateToEuclidean
              (fderiv ℝ (Y ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),c-X q⟫≠0) ∧
        let V := connectedComponentIn (X ⁻¹' ball c (2*r)) p
        IsOpen V ∧ p∈V ∧ IsCompact (closure V) ∧
        MapsTo X V (ball c (2*r)) ∧
        (∀ q∈frontier V, X q∈sphere c (2*r)) ∧
        (∀ q∈closure V, |⟪X q-c,n⟫|≤β*r ∧ |⟪X q-a,n⟫|≤β*r) ∧
        ∃ D : closedBall (0:ℂ) 1 ≃ₜ closure V,
          ∀ z, z.1∈ball (0:ℂ) 1 ↔ (D z).1∈V := by
  intro Y X
  let R := centeredHelicoidNormalization s.axes.pitch_ne
  obtain ⟨r,B,rp,small,balls⟩ := original_exterior_regular_thin_balls s positive
  obtain ⟨T,disks⟩ := original_transverse_ball_closed_disks s.toOriginalSmoothHelicoid R
    (r := 2*r) (by positivity)
  obtain ⟨emb,_,_⟩ := physical_frame_regular_minimal s.toOriginalSmoothHelicoid
  have proper : IsProperMap X :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp emb).isProperMap
  let _ : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  refine ⟨r,max B (T+r),rp,small,?_⟩
  intro p far
  obtain ⟨c,a,n,ah,unit,chord,near,veryNear,ca,slab,transverse⟩ :=
    balls (X p) (mem_range_self p) ((le_max_left _ _).trans far)
  have center : T≤‖c‖ := by
    have h := norm_sub_norm_le (X p) c
    rw [← dist_eq_norm] at h
    linarith [(le_max_right B (T+r)).trans far]
  have inside : X p∈ball c (2*r) := by
    apply mem_ball.mpr
    linarith
  obtain ⟨edge,disk⟩ := disks c center transverse p inside
  let V := connectedComponentIn (X ⁻¹' ball c (2*r)) p
  have ov : IsOpen V := (isOpen_ball.preimage proper.continuous).connectedComponentIn
  have contained : V⊆X ⁻¹' ball c (2*r) := connectedComponentIn_subset _ _
  have compactBall := proper.isCompact_preimage (isCompact_closedBall c (2*r))
  have subset : closure V⊆X ⁻¹' closedBall c (2*r) := closure_minimal
    (contained.trans (preimage_mono ball_subset_closedBall))
    (isClosed_closedBall.preimage proper.continuous)
  have compact : IsCompact (closure V) := compactBall.of_isClosed_subset isClosed_closure subset
  refine ⟨c,a,n,ah,unit,chord,near,veryNear,ca,transverse,ov,mem_connectedComponentIn inside,
    compact,contained,edge,?_,disk⟩
  intro q hq
  exact slab (X q) ⟨mem_range_self q,subset hq⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.original_exterior_regular_thin_balls
#print axioms TwoAxisHelicoid.original_exterior_thin_closed_disks
