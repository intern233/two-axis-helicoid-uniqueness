import TwoAxisHelicoid.PaperQuadraticSmoothBundleMaps
import TwoAxisHelicoid.BundleAtlasDifferentiability

/-! Smooth compatibility of genuine line-bundle atlases carrying
a given nondegenerate quadratic map. The identity is checked with two
distinct explicitly supplied atlases on the same original total space. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
variable {B:Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
variable {W:Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (eW:W ≃L[ℂ] ℂ)
variable (E K:B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)] [∀ b,Module ℝ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K] [VectorBundle ℝ W K]
  [ContMDiffVectorBundle ∞ W K 𝓘(ℝ,ℂ)]

include eW in
theorem quadratic_smooth_atlas_compatible
    (μ:∀ b,E b → K b)
    (hom:∀ b (a:ℂ) (v:E b),μ b (a • v)=a^2 • μ b v)
    (surj:∀ b,Function.Surjective (μ b))
    (fb₁ fb₂:FiberBundle ℂ E)
    (vb₁:letI:=fb₁;VectorBundle ℂ ℂ E)
    (vb₂:letI:=fb₂;VectorBundle ℂ ℂ E)
    (vr₁:letI:=fb₁;VectorBundle ℝ ℂ E)
    (vr₂:letI:=fb₂;VectorBundle ℝ ℂ E)
    (ha₁:letI:=fb₁;letI:=vr₁;ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ))
    (ha₂:letI:=fb₂;letI:=vr₂;ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ))
    (hμ₁:letI:=fb₁;ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,W)) ∞
      (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μ v.1 v.2⟩:Bundle.TotalSpace W K)))
    (hμ₂:letI:=fb₂;ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,W)) ∞
      (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μ v.1 v.2⟩:Bundle.TotalSpace W K))) :
    ContMDiffBetweenBundleAtlases E E 𝓘(ℝ,ℂ) fb₁ fb₂ ∞ id ∧
      ContMDiffBetweenBundleAtlases E E 𝓘(ℝ,ℂ) fb₂ fb₁ ∞ id := by
  constructor
  · exact quadratic_bundle_linear_map_smooth
      (fbE:=fb₁) (vbE:=vb₁) (vrE:=vr₁) (haE:=ha₁) (fbF:=fb₂) (vbF:=vb₂) (vrF:=vr₂) (haF:=ha₂)
      eW E E K μ μ hμ₁ hμ₂ hom surj hom surj (fun _=>LinearMap.id)
      continuous_id (fun _ _=>rfl)
  · exact quadratic_bundle_linear_map_smooth
      (fbE:=fb₂) (vbE:=vb₂) (vrE:=vr₂) (haE:=ha₂) (fbF:=fb₁) (vbF:=vb₁) (vrF:=vr₁) (haF:=ha₁)
      eW E E K μ μ hμ₂ hμ₁ hom surj hom surj (fun _=>LinearMap.id)
      continuous_id (fun _ _=>rfl)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_smooth_atlas_compatible
