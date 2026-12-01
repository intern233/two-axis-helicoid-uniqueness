import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology ContDiff Manifold

/-- Complex differentiability of a manifold map implies real differentiability
of the same order in the same actual charts. In particular a holomorphic
bundle map is smooth in the sense used in the definition of a spin structure. -/
theorem complex_contMDiff_real {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {n : ℕ∞ω} {f : M → N} (h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) n f) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) n f := by
  intro x
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp (h x)
  apply contMDiffAt_iff.mpr
  refine ⟨hc,?_⟩
  have d : ContDiffWithinAt ℂ n ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm)
      univ ((chartAt E x) x) := by
    simpa only [mfld_simps] using hd
  simpa only [mfld_simps] using d.restrict_scalars ℝ

/-- Scalar restriction for the product model used by vector-bundle atlases.
The `ModelProd` tags are retained, so no unrelated chart instance is chosen. -/
theorem complex_contMDiff_bundle_real {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace M] [ChartedSpace (ModelProd ℂ E) M]
    [TopologicalSpace N] [ChartedSpace (ModelProd ℂ F) N]
    {n : ℕ∞ω} {f : M → N}
    (h : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ,E)) (𝓘(ℂ).prod 𝓘(ℂ,F)) n f) :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,E)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,F)) n f := by
  intro x
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp (h x)
  exact contMDiffAt_iff.mpr ⟨hc,hd.restrict_scalars ℝ⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.complex_contMDiff_real

#print axioms TwoAxisHelicoid.complex_contMDiff_bundle_real
