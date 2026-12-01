import TwoAxisHelicoid.PaperBiholomorphicSpinPullbackSections
import TwoAxisHelicoid.PaperComplexVectorBundleReal

/-! The ordinary smooth pullback of any smooth complex line bundle.
No holomorphic structure on the given line bundle is assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
  (φ : Y ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Z)

def biholomorphicRealSmoothMap : ContMDiffMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y Z ∞ :=
  ⟨φ,(complex_contMDiff_real φ.contMDiff).of_le le_top⟩

variable (E : Z → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

instance biholomorphicSpinPullback_real_addCommGroup :
    ∀ y,AddCommGroup (BiholomorphicSpinPullbackFiber φ E y) :=
  fun y => inferInstanceAs (AddCommGroup (E (φ y)))

instance biholomorphicSpinPullback_real_smooth :
    ContMDiffVectorBundle ∞ ℂ (BiholomorphicSpinPullbackFiber φ E) 𝓘(ℝ,ℂ) :=
  inferInstanceAs (ContMDiffVectorBundle ∞ ℂ ((biholomorphicRealSmoothMap φ) *ᵖ E) 𝓘(ℝ,ℂ))

theorem biholomorphicSpinPullback_total_smooth :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun v : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E) =>
        (⟨φ v.1,v.2⟩ : Bundle.TotalSpace ℂ E)) := by
  intro v
  have hc := (Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id : ContMDiffAt (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (id : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E) → _) v)).2
  refine Bundle.contMDiffAt_totalSpace.mpr ⟨?_,?_⟩
  · exact (biholomorphicRealSmoothMap φ).contMDiff.contMDiffAt.comp v (Bundle.contMDiffAt_proj _)
  · exact hc

theorem biholomorphicSpinPullback_section_smooth (S : ∀ z,E z)
    (hS : ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun z => (⟨z,S z⟩ : Bundle.TotalSpace ℂ E))) :
    ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun y => (⟨y,S (φ y)⟩ : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E))) := by
  intro y
  have h := (Bundle.contMDiffAt_totalSpace.mp
    ((hS.comp (biholomorphicRealSmoothMap φ).contMDiff).contMDiffAt (x:=y))).2
  exact Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id,h⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.biholomorphicSpinPullback_section_smooth
