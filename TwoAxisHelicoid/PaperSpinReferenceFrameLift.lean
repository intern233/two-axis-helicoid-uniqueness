import TwoAxisHelicoid.PaperSpinNormalizedFrameReadings
import Mathlib.Topology.FiberBundle.Constructions

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology Bundle
variable {Y X:Type*} [TopologicalSpace Y] [TopologicalSpace X] (E:X→Type*)
    [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)] [∀ x,Module ℂ (E x)]
    [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

/-- A local moving scalar times a fixed bundle frame gives a continuous section
of the actual pullback bundle, whose topology is induced from the original one. -/
theorem spin_reference_frame_pullback_continuous (f:Y→X) (p:X) (U:Set Y)
    (c:Y→ℂ) (hf:ContinuousOn f U) (hc:ContinuousOn c U)
    (inside:MapsTo f U (trivializationAt ℂ E p).baseSet) :
    ContinuousOn (fun y=>(⟨y,c y • bundleUnitFrame E p (f y)⟩:TotalSpace ℂ (f *ᵖ E))) U := by
  let e:=trivializationAt ℂ E p
  have old:ContinuousOn (fun y=>(⟨f y,c y • bundleUnitFrame E p (f y)⟩:TotalSpace ℂ E)) U := by
    apply (e.toOpenPartialHomeomorph.continuousOn_symm.comp (hf.prodMk hc) (fun y hy=>e.mem_target.mpr (inside hy))).congr
    intro y hy
    have ok:=inside hy
    have mult:c y • bundleUnitFrame E p (f y)=e.symm (f y) (c y) := by
      let L:=e.linearEquivAt ℂ (f y) ok
      change c y • L.symm 1=L.symm (c y)
      rw [←map_smul,smul_eq_mul,mul_one]
    change (⟨f y,c y • bundleUnitFrame E p (f y)⟩:TotalSpace ℂ E)=e.toOpenPartialHomeomorph.symm (f y,c y)
    rw [mult]
    exact e.mk_symm ok (c y)
  apply (inducing_pullbackTotalSpaceEmbedding ℂ E f).continuousOn_iff.mpr
  exact continuousOn_id.prodMk old

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_reference_frame_pullback_continuous
