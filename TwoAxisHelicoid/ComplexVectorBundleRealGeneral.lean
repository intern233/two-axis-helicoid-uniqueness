import TwoAxisHelicoid.PaperComplexVectorBundleReal
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Scalar restriction retains the actual trivializations of a complex
vector bundle. A complex analytic bundle is smooth as a real bundle for
these same charts; this is used to compare the given and transported atlases. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Bundle Set Filter Topology
open scoped Topology ContDiff Manifold

variable {B : Type*} [TopologicalSpace B]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
variable (E : B → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
  [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]

abbrev complexTrivializationRealLinearGeneral (e : Trivialization F (π F E)) [e.IsLinear ℂ] :
    e.IsLinear ℝ where
  linear _ hb := (IsLinearMap.mk' _ (e.linear ℂ hb)).restrictScalars ℝ |>.isLinear

instance complexVectorBundleRealGeneral : VectorBundle ℝ F E where
  trivialization_linear' e _ := complexTrivializationRealLinearGeneral F E e
  continuousOn_coordChange' e e' _ _ := by
    let := complexTrivializationRealLinearGeneral F E e
    let := complexTrivializationRealLinearGeneral F E e'
    have h := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).continuous.comp_continuousOn
      (VectorBundle.continuousOn_coordChange' (R:=ℂ) e e')
    apply h.congr
    intro b hb
    ext v
    exact (e.coordChangeL_apply e' hb v).trans (e.coordChangeL_apply e' hb v).symm

variable [ChartedSpace ℂ B]

instance complexAnalyticVectorBundleRealGeneral [ContMDiffVectorBundle ω F E 𝓘(ℂ)] :
    ContMDiffVectorBundle ∞ F E 𝓘(ℝ,ℂ) where
  contMDiffOn_coordChangeL e e' _ _ := by
    have h := ContMDiffVectorBundle.contMDiffOn_coordChangeL (n:=ω) (IB:=𝓘(ℂ)) e e'
    have hr : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,F →L[ℂ] F) ∞
        (fun b => (e.coordChangeL ℂ e' b : F →L[ℂ] F)) (e.baseSet∩e'.baseSet) :=
      fun b hb => (complex_contMDiffWithinAt_real (h b hb)).of_le le_top
    have hs := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).contMDiff.comp_contMDiffOn hr
    apply hs.congr
    intro b hb
    ext v
    exact (e.coordChangeL_apply e' hb v).trans (e.coordChangeL_apply e' hb v).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complexVectorBundleRealGeneral
#print axioms TwoAxisHelicoid.Paper.complexAnalyticVectorBundleRealGeneral
