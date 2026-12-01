import TwoAxisHelicoid.PaperComplexVectorBundleReal

/-! Scalar restriction for arbitrary complex model fibers, retaining the
actual ordinary bundle trivializations (in particular for cotangent bundles). -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Bundle Set Filter Topology
open scoped Topology ContDiff Manifold
variable {B : Type*} [TopologicalSpace B] (F : Type*)
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  (E : B → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
  [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]

abbrev complexModelTrivializationRealLinear (e : Trivialization F (π F E)) [e.IsLinear ℂ] :
    e.IsLinear ℝ where
  linear _ hb := (IsLinearMap.mk' _ (e.linear ℂ hb)).restrictScalars ℝ |>.isLinear

abbrev complexModelVectorBundleReal : VectorBundle ℝ F E where
  trivialization_linear' e _ := complexModelTrivializationRealLinear F E e
  continuousOn_coordChange' e e' _ _ := by
    let := complexModelTrivializationRealLinear F E e
    let := complexModelTrivializationRealLinear F E e'
    have h := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).continuous.comp_continuousOn
      (VectorBundle.continuousOn_coordChange' (R:=ℂ) e e')
    apply h.congr
    intro b hb
    ext v
    exact (e.coordChangeL_apply e' hb v).trans (e.coordChangeL_apply e' hb v).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complexModelVectorBundleReal
