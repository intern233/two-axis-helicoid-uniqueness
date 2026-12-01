import TwoAxisHelicoid.PaperComplexVectorBundleReal

/-! The real and complex scalar actions in the same ordinary bundle
atlas are compatible; this is derived, not an extra spin hypothesis. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Bundle

theorem complexLineBundle_scalar_compatible {B:Type*} [TopologicalSpace B]
    (E:B → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)]
    [∀ b,Module ℂ (E b)] [∀ b,Module ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] (b:B) : IsScalarTower ℝ ℂ (E b) := by
  let e:=trivializationAt ℂ E b
  have hb:b∈e.baseSet:=mem_baseSet_trivializationAt _ _ _
  let T:=e.continuousLinearEquivAt ℂ b hb
  have real (r:ℝ) (v:E b):T (r • v)=r • T v:=
    (e.continuousLinearEquivAt ℝ b hb).map_smul r v
  refine ⟨?_⟩
  intro r c v
  apply T.injective
  rw [T.map_smul,real,T.map_smul]
  exact smul_assoc r c (T v)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complexLineBundle_scalar_compatible
