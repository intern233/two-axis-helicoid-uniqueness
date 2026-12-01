import TwoAxisHelicoid.PaperSmoothBiholomorphicSpinPullback
import TwoAxisHelicoid.PaperCotangentBiholomorphicPullback
import TwoAxisHelicoid.PaperSurfaceSpinDefinitions

/-! Pullback regularity for an arbitrary SMOOTH spin square on a genuine
Riemann surface, without assuming the input line or square holomorphic. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
  (φ : Y ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Z)
variable (E : Z → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

 theorem biholomorphicSpinPullbackSquare_smooth (μ:∀ z,E z → SurfaceCanonicalFiber z)
    (smooth:ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
      (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μ v.1 v.2⟩:SurfaceCotangentTotal (Y:=Z)))) :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
      (fun v:Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E)=>
        (⟨v.1,biholomorphicSpinPullbackSquare φ E μ v.1 v.2⟩:SurfaceCotangentTotal (Y:=Y))) := by
  have original:=smooth.comp (biholomorphicSpinPullback_total_smooth φ E)
  have into:ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞
      (fun v:Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E)=>
        (⟨v.1,μ (φ v.1) v.2⟩:PulledBackSurfaceCotangent φ)):=by
    intro v
    have h:=(Bundle.contMDiffAt_totalSpace.mp (original.contMDiffAt (x:=v))).2
    exact Bundle.contMDiffAt_totalSpace.mpr ⟨Bundle.contMDiffAt_proj _,h⟩
  have pull:ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ (biholomorphicCotangentPullback φ):=
    (complex_contMDiff_bundle_real (biholomorphicCotangentPullback_holomorphic φ)).of_le le_top
  exact pull.comp into

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.biholomorphicSpinPullbackSquare_smooth
