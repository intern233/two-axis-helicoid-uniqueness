import TwoAxisHelicoid.PaperComplexVectorBundleModelReal

/-! Real smoothness of a holomorphic vector bundle of arbitrary complex
model dimension, with exactly the original ordinary bundle charts. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Bundle Set Filter Topology
open scoped Topology ContDiff Manifold
variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] (E : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
  [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContMDiffVectorBundle ω F E 𝓘(ℂ)]

abbrev complexModelAnalyticVectorBundleReal :
    letI := complexModelVectorBundleReal F E
    ContMDiffVectorBundle ∞ F E 𝓘(ℝ,ℂ) := by
  let := complexModelVectorBundleReal F E
  exact {
    contMDiffOn_coordChangeL := by
      intro e e' _ _
      have h := ContMDiffVectorBundle.contMDiffOn_coordChangeL (n:=ω) (IB:=𝓘(ℂ)) e e'
      have hr : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,F →L[ℂ] F) ∞
          (fun b => (e.coordChangeL ℂ e' b : F →L[ℂ] F)) (e.baseSet∩e'.baseSet) :=
        fun b hb => (complex_contMDiffWithinAt_real (h b hb)).of_le le_top
      have hs := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).contMDiff.comp_contMDiffOn hr
      apply hs.congr
      intro b hb
      ext v
      exact (e.coordChangeL_apply e' hb v).trans (e.coordChangeL_apply e' hb v).symm }

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complexModelAnalyticVectorBundleReal
