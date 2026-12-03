import TwoAxisHelicoid.PaperRawAxisAndTwistingCone
import TwoAxisHelicoid.PaperCompactDoublePoleBridge
import TwoAxisHelicoid.PaperRawImageUnitNormal
import TwoAxisHelicoid.PaperRawOriginalGaussHeightSign
import TwoAxisHelicoid.PaperTheorem15

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology Manifold ContDiff

/-- The double-pole model on the original parametrized surface is forced
by the two physical rotating sheets and its contained vertical axis. -/
theorem PaperSurface.compact_poles_of_vertical_axis_and_twisting_cone (s : PaperSurface)
    (vertical : x3Axis ⊆ s.image) (d : PhysicalTwistingConeData s.image) :
    Nonempty (CompactDoublePoleModel s.position) := by
  have raw : IsEmbeddedMinimalPuncturedTorus s.image := ⟨s,rfl⟩
  obtain ⟨N,normal⟩ := raw_punctured_torus_has_geometric_unit_normal raw
  obtain ⟨S,hS⟩ := geometric_unit_normal_has_induced_atlas raw normal
  obtain ⟨E,he,_,_,⟨D⟩⟩ := raw_vertical_axis_twisting_cone_compact_double_poles raw normal hS vertical d
  exact s.compactDoublePoles_of_image_model D

/-- Exact Theorem 1.2 reduced to existence of two twisting exterior graphs
in a frame aligning a contained line with the vertical axis. The
geometric reduction mentions neither analytic data nor a curvature bound. -/
theorem theorem12_of_framed_vertical_axis_and_twisting_cone
    (geometry : ∀ s : PaperSurface, ContainsOrthogonalLines s.image →
      ∃ F : HelicoidSpatialFrame, x3Axis ⊆ (s.transport F).image ∧
        Nonempty (PhysicalTwistingConeData (s.transport F).image)) : Theorem12 := by
  have finish (s : PaperSurface) (lines : ContainsOrthogonalLines s.image) :
      ∃ H, IsHelicoid H ∧ DistTendsToZero s.image H := by
    obtain ⟨F,vertical,⟨d⟩⟩ := geometry s lines
    obtain ⟨D⟩ := (s.transport F).compact_poles_of_vertical_axis_and_twisting_cone vertical d
    obtain ⟨H,⟨Z,axis⟩,near⟩ := (s.transport F).asymptotic_helicoid_of_compactDoublePoles D
    have image_eq : (s.transport F).image = F.isometry '' s.image := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨coordinateToEuclidean (s.position x),⟨x,rfl⟩,rfl⟩
      · rintro ⟨_,⟨x,rfl⟩,rfl⟩
        exact ⟨x,rfl⟩
    rw [image_eq] at near
    exact ⟨F.isometry.symm '' H,⟨F.isometry.symm '' Z,helicoidAxis_isometry F.isometry.symm axis⟩,
      dist_isometry_image F.isometry near⟩
  intro M₁ M₂ h₁ o₁ h₂ o₂
  obtain ⟨s₁,rfl⟩ := h₁
  obtain ⟨s₂,rfl⟩ := h₂
  exact theorem_1_2_given_asymptotic_helicoids s₁.image s₂.image ⟨s₁,rfl⟩ o₁
    (finish s₁ o₁) ⟨s₂,rfl⟩ o₂ (finish s₂ o₂)

end TwoAxisHelicoid.Paper
