import TwoAxisHelicoid.PaperGraphPairCompactModel
import TwoAxisHelicoid.PaperTheorem15

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology Manifold ContDiff

/-- The explicit graph coverage and geometric pole-cap bound suffice in an
arbitrary chosen frame. The affine frame may differ between surfaces. -/
def HasTwistingPairAndPolarBound (M : Set E3) : Prop :=
  HasPhysicalTwistingGraphPair M ∧
    ∃ (N : E3 → E3) (S : ChartedSpace ℂ M), IsGeometricUnitNormalField M N ∧
      IsComplexStructureOf M N S ∧
      (letI := S
       ∀ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
         ∃ ν C : ℝ, ν < 1 ∧ 0 ≤ C ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
           ν ≤ |(N (E.coord.symm z:E3)) 2| →
             |chartGaussianCurvature ((fun x : M => WithLp.ofLp (x:E3)) ∘ E.coord.symm) z| ≤ C)

theorem PaperSurface.image_after_frame (s : PaperSurface) (F : HelicoidSpatialFrame) :
    (s.transport F).image = F.isometry '' s.image := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨coordinateToEuclidean (s.position x),⟨x,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩

theorem PaperSurface.asymptotic_of_framed_twisting_pair_and_polar_bound (s : PaperSurface)
    (F : HelicoidSpatialFrame) (h : HasTwistingPairAndPolarBound (s.transport F).image) :
    ∃ H, IsHelicoid H ∧ DistTendsToZero s.image H := by
  rcases h with ⟨pair,N,S,normal,hS,cap⟩
  obtain ⟨D⟩ := (s.transport F).compact_model_of_graph_pair_and_cap normal hS pair cap
  obtain ⟨H,⟨Z,axis⟩,near⟩ := (s.transport F).asymptotic_helicoid_of_compactDoublePoles D
  rw [s.image_after_frame] at near
  exact ⟨F.isometry.symm '' H,⟨F.isometry.symm '' Z,helicoidAxis_isometry F.isometry.symm axis⟩,
    dist_isometry_image F.isometry near⟩

/-- Reduction of the exact public theorem to a frame with two physical
graph sheets and a polar curvature bound for each two-line input surface. -/
theorem theorem12_of_framed_graph_pair_and_polar_bound
    (geometry : ∀ s : PaperSurface, ContainsOrthogonalLines s.image →
      ∃ F : HelicoidSpatialFrame, HasTwistingPairAndPolarBound (s.transport F).image) : Theorem12 := by
  have finish (s : PaperSurface) (lines : ContainsOrthogonalLines s.image) :
      ∃ H, IsHelicoid H ∧ DistTendsToZero s.image H := by
    obtain ⟨F,h⟩ := geometry s lines
    exact s.asymptotic_of_framed_twisting_pair_and_polar_bound F h
  intro M₁ M₂ h₁ o₁ h₂ o₂
  obtain ⟨s₁,rfl⟩ := h₁
  obtain ⟨s₂,rfl⟩ := h₂
  exact theorem_1_2_given_asymptotic_helicoids s₁.image s₂.image ⟨s₁,rfl⟩ o₁ (finish s₁ o₁)
    ⟨s₂,rfl⟩ o₂ (finish s₂ o₂)

end TwoAxisHelicoid.Paper
