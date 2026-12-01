import TwoAxisHelicoid.PaperQuadraticBundleMaps
import TwoAxisHelicoid.BundleAtlasDifferentiability

/-! Uniqueness of the genuine holomorphic line-bundle structure carrying
a given nondegenerate quadratic map. The identity is checked with two
distinct explicitly supplied atlases on the same original total space. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
variable {B:Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
variable {W:Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (eW:W ≃L[ℂ] ℂ)
variable (E K:B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K]
  [ContMDiffVectorBundle ω W K 𝓘(ℂ)]

include eW in
theorem quadratic_holomorphic_atlas_unique
    (μ:∀ b,E b → K b)
    (hom:∀ b (a:ℂ) (v:E b),μ b (a • v)=a^2 • μ b v)
    (surj:∀ b,Function.Surjective (μ b))
    (fb₁ fb₂:FiberBundle ℂ E)
    (vb₁:letI:=fb₁;VectorBundle ℂ ℂ E)
    (vb₂:letI:=fb₂;VectorBundle ℂ ℂ E)
    (ha₁:letI:=fb₁;letI:=vb₁;ContMDiffVectorBundle ω ℂ E 𝓘(ℂ))
    (ha₂:letI:=fb₂;letI:=vb₂;ContMDiffVectorBundle ω ℂ E 𝓘(ℂ))
    (hμ₁:letI:=fb₁;ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
      (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μ v.1 v.2⟩:Bundle.TotalSpace W K)))
    (hμ₂:letI:=fb₂;ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
      (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μ v.1 v.2⟩:Bundle.TotalSpace W K))) :
    ContMDiffBetweenBundleAtlases E E 𝓘(ℂ) fb₁ fb₂ ω id ∧
      ContMDiffBetweenBundleAtlases E E 𝓘(ℂ) fb₂ fb₁ ω id := by
  constructor
  · exact quadratic_bundle_linear_map_holomorphic
      (fbE:=fb₁) (vbE:=vb₁) (haE:=ha₁) (fbF:=fb₂) (vbF:=vb₂) (haF:=ha₂)
      eW E E K μ μ hμ₁ hμ₂ hom surj (fun _=>LinearMap.id)
      continuous_id (fun _ _=>rfl)
  · exact quadratic_bundle_linear_map_holomorphic
      (fbE:=fb₂) (vbE:=vb₂) (haE:=ha₂) (fbF:=fb₁) (vbF:=vb₁) (haF:=ha₁)
      eW E E K μ μ hμ₂ hμ₁ hom surj (fun _=>LinearMap.id)
      continuous_id (fun _ _=>rfl)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_holomorphic_atlas_unique
