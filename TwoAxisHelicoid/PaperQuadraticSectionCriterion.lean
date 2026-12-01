import TwoAxisHelicoid.PaperQuadraticLocalFrames
import TwoAxisHelicoid.PaperSurfaceSpinHolomorphicSquare

/-! The local-section criterion itself implies holomorphy of the actual
quadratic total-space map. This removes a potential extra hypothesis from
the uniqueness statement of Definition 8.1(3). -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000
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

include eW in
theorem quadratic_map_holomorphic_of_section_criterion
    (μ : ∀ y,E y → K y)
    (hom : ∀ y (a : ℂ) (v : E y),μ y (a • v)=a^2 • μ y v)
    (sections : ∀ (S : ∀ y,E y) (q : Y),
      (∀ᶠ y in 𝓝 q,ContinuousAt (fun b=>(⟨b,S b⟩:Bundle.TotalSpace ℂ E)) y) →
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
        (fun b=>(⟨b,S b⟩:Bundle.TotalSpace ℂ E)) q →
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
        (fun b=>(⟨b,μ b (S b)⟩:Bundle.TotalSpace W K)) q) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
      (fun v:Bundle.TotalSpace ℂ E=>(⟨v.1,μ v.1 v.2⟩:Bundle.TotalSpace W K)) := by
  intro v
  let q:=v.1
  let e:=trivializationAt ℂ E q
  let k:=trivializationAt W K q
  have he:q∈e.baseSet:=mem_baseSet_trivializationAt ℂ E q
  have hk:q∈k.baseSet:=mem_baseSet_trivializationAt W K q
  have hframe:=sections (bundleUnitFrame E q) q (by
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    exact (bundleUnitFrame_holomorphic E q y hy).continuousAt)
    (bundleUnitFrame_holomorphic E q q he)
  have hp:ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (quadraticLocalFrameCoefficient eW E K μ q) q:=
    eW.contDiff.contMDiff.contMDiffAt.comp q
      (((k.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
        (k.open_source.mem_nhds (k.mem_source.mpr hk))).comp q hframe).snd
  have hv:=((e.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
    (e.open_source.mem_nhds (e.mem_source.mpr he))).snd
  have hc:=eW.symm.contDiff.contMDiff.contMDiffAt.comp v
    ((hv.pow 2).mul (hp.comp v (Bundle.contMDiffAt_proj _)))
  rw [k.contMDiffAt_iff (k.mem_source.mpr hk)]
  refine ⟨(Bundle.contMDiff_proj E).contMDiffAt,?_⟩
  apply hc.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj ℂ E).continuousAt.eventually
    (inter_mem (e.open_baseSet.mem_nhds he) (k.open_baseSet.mem_nhds hk))] with w hw
  apply eW.injective
  dsimp only [Function.comp_apply]
  rw [eW.apply_symm_apply]
  exact quadraticLocalFrameCoefficient_factor eW E K μ hom q w.1 hw.1 hw.2 w.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_map_holomorphic_of_section_criterion
