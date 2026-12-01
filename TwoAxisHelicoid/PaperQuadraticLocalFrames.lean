import TwoAxisHelicoid.PaperQuadraticBundleSectionModel
import TwoAxisHelicoid.PaperMeromorphicBundleSections

/-! Genuine local unit frames and their actual quadratic coefficients. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2400000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (eW : W ≃L[ℂ] ℂ)
variable (E K : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K]
  [ContMDiffVectorBundle ω W K 𝓘(ℂ)]
variable (μ : ∀ b,E b → K b)
  (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
    (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,μ v.1 v.2⟩ : Bundle.TotalSpace W K)))
  (hhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hsurj : ∀ b,Function.Surjective (μ b))


def bundleUnitFrame (q y : Y) : E y := (trivializationAt ℂ E q).symm y 1

def quadraticLocalFrameCoefficient (q y : Y) : ℂ :=
  eW ((trivializationAt W K q) ⟨y,μ y (bundleUnitFrame E q y)⟩).2

omit [ChartedSpace ℂ Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem bundleUnitFrame_nonzero (q y : Y) (hy : y∈(trivializationAt ℂ E q).baseSet) :
    bundleUnitFrame E q y≠0 := by
  let A:=(trivializationAt ℂ E q).continuousLinearEquivAt ℂ y hy
  intro hz
  have h : A (bundleUnitFrame E q y)=1:=A.apply_symm_apply 1
  rw [hz,map_zero] at h
  exact zero_ne_one h

theorem bundleUnitFrame_holomorphic (q y : Y) (hy : y∈(trivializationAt ℂ E q).baseSet) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun z => (⟨z,bundleUnitFrame E q z⟩ : Bundle.TotalSpace ℂ E)) y := by
  let e:=trivializationAt ℂ E q
  have hh := (e.contMDiffOn_symm (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
    (e.open_target.mem_nhds (show (y,(1:ℂ))∈e.target from e.mem_target.mpr hy))
  apply (hh.comp y (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hy] with b hb
  exact e.mk_symm hb 1

include hμ in
theorem quadraticLocalFrameCoefficient_holomorphic (q y : Y)
    (hyE : y∈(trivializationAt ℂ E q).baseSet) (hyK : y∈(trivializationAt W K q).baseSet) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (quadraticLocalFrameCoefficient eW E K μ q) y := by
  let k:=trivializationAt W K q
  have hm : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
      (fun z => (⟨z,μ z (bundleUnitFrame E q z)⟩ : Bundle.TotalSpace W K)) y :=
    (hμ ⟨y,bundleUnitFrame E q y⟩).comp y (bundleUnitFrame_holomorphic E q y hyE)
  have hk : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,W)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
      k (⟨y,μ y (bundleUnitFrame E q y)⟩ : Bundle.TotalSpace W K) :=
    (k.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
      (k.open_source.mem_nhds (k.mem_source.mpr hyK))
  exact eW.contDiff.contMDiff.contMDiffAt.comp y (hk.comp y hm).snd

omit [ChartedSpace ℂ Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [ContMDiffVectorBundle ω W K 𝓘(ℂ)] in
include hhom hsurj in
theorem quadraticLocalFrameCoefficient_nonzero (q y : Y)
    (hyE : y∈(trivializationAt ℂ E q).baseSet) (hyK : y∈(trivializationAt W K q).baseSet) :
    quadraticLocalFrameCoefficient eW E K μ q y≠0 := by
  have hn:=quadraticModelFiber_ne_zero eW E K μ hhom hsurj y (bundleUnitFrame_nonzero E q y hyE)
  let B:=(trivializationAt W K q).continuousLinearEquivAt ℂ y hyK
  intro hz
  exact hn (B.injective (eW.injective (hz.trans (map_zero eW).symm) |>.trans (map_zero B).symm))

omit [ChartedSpace ℂ Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [ContMDiffVectorBundle ω W K 𝓘(ℂ)] in
include hhom in
theorem quadraticLocalFrameCoefficient_factor (q y : Y)
    (hyE : y∈(trivializationAt ℂ E q).baseSet) (hyK : y∈(trivializationAt W K q).baseSet)
    (v : E y) :
    eW ((trivializationAt W K q) ⟨y,μ y v⟩).2=
      ((trivializationAt ℂ E q) ⟨y,v⟩).2^2*quadraticLocalFrameCoefficient eW E K μ q y := by
  let e:=trivializationAt ℂ E q
  let k:=trivializationAt W K q
  have hv : v=(e ⟨y,v⟩).2 • bundleUnitFrame E q y := by
    let A:=e.continuousLinearEquivAt ℂ y hyE
    apply A.injective
    rw [map_smul]
    change (e ⟨y,v⟩).2=(e ⟨y,v⟩).2*A (A.symm 1)
    rw [A.apply_symm_apply,mul_one]
  have hmv : μ y v=(e ⟨y,v⟩).2^2 • μ y (bundleUnitFrame E q y) := by
    calc μ y v=μ y ((e ⟨y,v⟩).2 • bundleUnitFrame E q y):=congrArg (μ y) hv
         _=_:=hhom y _ _
  change eW (k ⟨y,μ y v⟩).2=_
  rw [hmv,(k.linear ℂ hyK).map_smul,map_smul]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadraticLocalFrameCoefficient_holomorphic
#print axioms TwoAxisHelicoid.Paper.quadraticLocalFrameCoefficient_factor
