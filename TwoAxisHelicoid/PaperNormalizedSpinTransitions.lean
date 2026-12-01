import TwoAxisHelicoid.PaperNormalizedSpinTrivializations

/-! Holomorphic transition functions of the newly constructed normalized
frames. Only the target line bundle is assumed holomorphic; the source
is the original ordinary continuous line bundle. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2600000
variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (eW : W ≃L[ℂ] ℂ)
variable (E K : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K]
  [ContMDiffVectorBundle ω W K 𝓘(ℂ)]
variable (μ : ∀ b,E b → K b)
  (hμ : Continuous (fun v : Bundle.TotalSpace ℂ E =>
    (⟨v.1,μ v.1 v.2⟩ : Bundle.TotalSpace W K)))
  (hhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hsurj : ∀ b,Function.Surjective (μ b))

def normalizedQuadraticTransitionScalar (i j b:B) : ℂ :=
  ((normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj j)
    ⟨b,(quadraticNormalizedFrameData eW E K μ hμ hhom hsurj i).frame b⟩).2

theorem normalizedQuadraticTransition_holomorphic (i j b:B)
    (hi:b∈(normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj i).baseSet)
    (hj:b∈(normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj j).baseSet) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (normalizedQuadraticTransitionScalar eW E K μ hμ hhom hsurj i j) b := by
  let T:=normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj
  let D:=quadraticNormalizedFrameData eW E K μ hμ hhom hsurj
  let ki:=trivializationAt W K i
  let kj:=trivializationAt W K j
  have hki:b∈ki.baseSet:=(D i).sub hi |>.2
  have hkj:b∈kj.baseSet:=(D j).sub hj |>.2
  have hc:∀ᶠ y in 𝓝 b,ContinuousAt
      (normalizedQuadraticTransitionScalar eW E K μ hμ hhom hsurj i j) y:=by
    filter_upwards [(T i).open_baseSet.mem_nhds hi,(T j).open_baseSet.mem_nhds hj] with y hyi hyj
    exact ((show ContinuousAt (T j) (⟨y,(D i).frame y⟩:Bundle.TotalSpace ℂ E) from
      (T j).continuousAt ((T j).mem_source.mpr hyj)).comp
      (f:=fun z:B=>(⟨z,(D i).frame z⟩:Bundle.TotalSpace ℂ E)) ((D i).continuous y hyi)).snd
  have hk:ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun y=>eW ((ki.coordChangeL ℂ kj y) (eW.symm 1))) b:=by
    exact eW.contDiff.contMDiff.contMDiffAt.comp b
      ((contMDiffAt_coordChangeL (IB:=𝓘(ℂ)) (n:=ω) hki hkj).clm_apply contMDiffAt_const)
  apply contMDiffAt_of_continuous_square hc
  apply hk.congr_of_eventuallyEq
  filter_upwards [(T i).open_baseSet.mem_nhds hi,(T j).open_baseSet.mem_nhds hj] with y hyi hyj
  have eq:=normalizedQuadraticTrivialization_square eW E K μ hμ hhom hsurj j y hyj ((D i).frame y)
  rw [(D i).square y hyi] at eq
  rw [ki.coordChangeL_apply kj ⟨(D i).sub hyi |>.2,(D j).sub hyj |>.2⟩]
  exact eq.symm

theorem normalizedQuadratic_coordChange_holomorphic (i j:B) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,ℂ →L[ℂ] ℂ) ω
      (fun b=>(normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj i).coordChangeL ℂ
        (normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj j) b : B → ℂ →L[ℂ] ℂ)
      ((normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj i).baseSet∩
        (normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj j).baseSet) := by
  intro b hb
  let T:=normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj
  let D:=quadraticNormalizedFrameData eW E K μ hμ hhom hsurj
  have h:ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ →L[ℂ] ℂ) ω
      (fun y=>normalizedQuadraticTransitionScalar eW E K μ hμ hhom hsurj i j y •
        ContinuousLinearMap.id ℂ ℂ) b:=
    (normalizedQuadraticTransition_holomorphic eW E K μ hμ hhom hsurj i j b hb.1 hb.2).smul contMDiffAt_const
  apply (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(T i).open_baseSet.mem_nhds hb.1,(T j).open_baseSet.mem_nhds hb.2] with y hyi hyj
  apply ContinuousLinearMap.ext
  intro z
  change (T i).coordChangeL ℂ (T j) y z=
    normalizedQuadraticTransitionScalar eW E K μ hμ hhom hsurj i j y*z
  rw [(T i).coordChangeL_apply (T j) ⟨hyi,hyj⟩,
    normalizedQuadraticTrivialization_symm eW E K μ hμ hhom hsurj i y hyi z,
    ((T j).linear ℂ hyj).map_smul]
  exact mul_comm _ _

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalizedQuadratic_coordChange_holomorphic
