import TwoAxisHelicoid.PaperUniformEndDisks
import TwoAxisHelicoid.MinimalSurfaceGenericRadii
import TwoAxisHelicoid.MinimalBallDiskPackage

/-!
Actual disks centered at any far surface point, at every scale below its
distance from one fixed core. The cutting radius is selected by Sard's theorem;
the center is kept fixed. No asymptote, curvature bound or axis is an input.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Topology
open scoped ContDiff Manifold RealInnerProductSpace

theorem PaperSurface.regular_charts (s : PaperSurface) :
    ∀ p, RegularImmersionChart s.position (chartAt ℂ p) :=
  fun p z hz => smooth_surface_regular_manifold_chart s.smooth s.immersion p z hz

/-- A genuine disk about each sufficiently far point at each admissible scale.
The package's slab parameter is `2`, the trivial bound furnished by a ball;
it carries no thin-layer or asymptotic hypothesis. -/
theorem paper_centered_end_disks (s : PaperSurface) :
    let X := coordinateToEuclidean ∘ s.position
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r → ∀ p : s.carrier, B+5*r ≤ ‖X p‖ →
      ∃ R ∈ Ioo (4*r) (5*r),
        let V := connectedComponentIn (X ⁻¹' ball (X p) R) p
        p ∈ V ∧ ThinSlabVerticalDisk s.carrier
          (fun q => s.position q-s.position p) V (R/2) 2 ∧
        ∀ q : s.carrier, dist (X q) (X p)=R →
          ∃ a : s.carrier, q∈(chartAt ℂ a).source ∧ ∃ v : ℂ,
            ⟪coordinateToEuclidean
              (fderiv ℝ (s.position ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),X p-X q⟫≠0 := by
  intro X
  let : SecondCountableTopology s.carrier := s.closedEmbedding.isEmbedding.secondCountableTopology
  let : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨B,Bp,cuts⟩ := paper_transverse_ball_closed_disks_outside_fixed_core s
    (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
  refine ⟨B,Bp,?_⟩
  intro r rp p far
  obtain ⟨R,bounds,transverse⟩ := minimal_surface_exists_regular_radius s.regular_charts s.minimal
    (X p) (show 0 ≤ 4*r by positivity) (show 4*r < 5*r by linarith)
  have Rp : 0 < R := lt_trans (by positivity) bounds.1
  have contained : X p ∈ ball (X p) R := mem_ball_self Rp
  obtain ⟨edge,D,interior⟩ := cuts R Rp (X p) (by linarith [bounds.2]) transverse p contained
  let V := connectedComponentIn (X ⁻¹' ball (X p) R) p
  have openV : IsOpen V := (isOpen_ball.preimage
    (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)).connectedComponentIn
  refine ⟨R,bounds,mem_connectedComponentIn contained,?_,transverse⟩
  exact centered_minimal_ball_disk_package s.closedEmbedding s.regular_charts s.minimal p Rp openV
    (connectedComponentIn_subset _ _) edge transverse ⟨D,interior⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_centered_end_disks
