import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.Complex.Basic

/-! Differentiability with two explicitly named bundle atlases. This
prevents the identity map between different atlases on the same total
space from silently being interpreted using one atlas on both sides. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Bundle
open scoped Manifold ContDiff
variable {𝕜:Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
variable {B:Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
variable (E F:B → Type*)
  [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
  [∀ b,TopologicalSpace (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)]

def ContMDiffBetweenBundleAtlases (I:ModelWithCorners 𝕜 ℂ ℂ)
    (fbE:FiberBundle ℂ E) (fbF:FiberBundle ℂ F) (n:ℕ∞ω)
    (f:Bundle.TotalSpace ℂ E → Bundle.TotalSpace ℂ F) : Prop :=
  @ContMDiff 𝕜 _ _ _ _ _ _ (I.prod 𝓘(𝕜,ℂ)) _ _
    (@FiberBundle.chartedSpace B ℂ E _ _ _ ℂ _ _ _ fbE)
    _ _ _ _ _ (I.prod 𝓘(𝕜,ℂ)) _ _
    (@FiberBundle.chartedSpace B ℂ F _ _ _ ℂ _ _ _ fbF) n f

end TwoAxisHelicoid.Paper
