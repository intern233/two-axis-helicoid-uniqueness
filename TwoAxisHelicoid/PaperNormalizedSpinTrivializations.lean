import TwoAxisHelicoid.PaperQuadraticNormalizedFrames
import TwoAxisHelicoid.ComplexLineLocalFrame

/-! Normalized trivializations on the SAME original complex line bundle.
The actual quadratic map becomes the literal square in these coordinates.
These local trivializations are constructed, not supplied as assumptions. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2400000
variable {B : Type*} [TopologicalSpace B]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (eW : W ≃L[ℂ] ℂ)
variable (E K : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K]
variable (μ : ∀ b,E b → K b)
  (hμ : Continuous (fun v : Bundle.TotalSpace ℂ E =>
    (⟨v.1,μ v.1 v.2⟩ : Bundle.TotalSpace W K)))
  (hhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hsurj : ∀ b,Function.Surjective (μ b))

structure QuadraticNormalizedFrameData (q:B) where
  domain:Set B
  member:q∈domain
  isOpen:IsOpen domain
  sub:domain⊆(trivializationAt ℂ E q).baseSet∩(trivializationAt W K q).baseSet
  frame:∀ b,E b
  continuous:∀ b∈domain,ContinuousAt (fun y=>(⟨y,frame y⟩:Bundle.TotalSpace ℂ E)) b
  nonzero:∀ b∈domain,frame b≠0
  square:∀ b∈domain,μ b (frame b)=(trivializationAt W K q).symm b (eW.symm 1)

def quadraticNormalizedFrameData (q:B) : QuadraticNormalizedFrameData eW E K μ q :=
  Classical.choice (by
    obtain ⟨U,hq,hU,hs,r,hr⟩:=quadratic_local_normalized_frame eW E K μ hμ hhom hsurj q
    exact ⟨⟨U,hq,hU,hs,r,fun b hb=>(hr b hb).1,
      fun b hb=>(hr b hb).2.1,fun b hb=>(hr b hb).2.2⟩⟩)

def normalizedQuadraticTrivialization (q:B) :
    Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → B) :=
  let d:=quadraticNormalizedFrameData eW E K μ hμ hhom hsurj q
  lineFrameTrivialization E (trivializationAt ℂ E q) d.frame d.domain d.isOpen
    (fun _ h=>(d.sub h).1) d.nonzero d.continuous

instance normalizedQuadraticTrivialization_linear (q:B) :
    (normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj q).IsLinear ℂ := by
  let d:=quadraticNormalizedFrameData eW E K μ hμ hhom hsurj q
  exact lineFrameTrivialization_linear E (trivializationAt ℂ E q) d.frame d.domain d.isOpen
    (fun _ h=>(d.sub h).1) d.nonzero d.continuous

theorem normalizedQuadraticTrivialization_mem (q:B) :
    q∈(normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj q).baseSet :=
  (quadraticNormalizedFrameData eW E K μ hμ hhom hsurj q).member

theorem normalizedQuadraticTrivialization_square (q b:B)
    (hb:b∈(normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj q).baseSet)
    (v:E b) :
    eW ((trivializationAt W K q) ⟨b,μ b v⟩).2=
      ((normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj q) ⟨b,v⟩).2^2 := by
  let d:=quadraticNormalizedFrameData eW E K μ hμ hhom hsurj q
  let e:=trivializationAt ℂ E q
  let k:=trivializationAt W K q
  let z:=lineFrameCoordinate E e d.frame b v
  have rep:z • d.frame b=v:=lineFrameCoordinate_spec E e d.frame (d.sub hb).1 (d.nonzero b hb) v
  have eq:μ b v=z^2 • μ b (d.frame b):=by
    calc μ b v=μ b (z • d.frame b):=congrArg (μ b) rep.symm
         _=z^2 • μ b (d.frame b):=hhom b z (d.frame b)
  rw [eq,d.square b hb,(k.linear ℂ (d.sub hb).2).map_smul,map_smul]
  rw [k.apply_mk_symm (d.sub hb).2,eW.apply_symm_apply]
  exact mul_one _

theorem normalizedQuadraticTrivialization_symm (q b:B)
    (hb:b∈(normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj q).baseSet)
    (z:ℂ) :
    (normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj q).symm b z=
      z • (quadraticNormalizedFrameData eW E K μ hμ hhom hsurj q).frame b := by
  let T:=normalizedQuadraticTrivialization eW E K μ hμ hhom hsurj q
  let d:=quadraticNormalizedFrameData eW E K μ hμ hhom hsurj q
  apply (T.continuousLinearEquivAt ℂ b hb).injective
  change (T ⟨b,T.symm b z⟩).2=(T ⟨b,z • d.frame b⟩).2
  rw [T.apply_mk_symm hb]
  exact (lineFrameCoordinate_smul_root E (trivializationAt ℂ E q) d.frame
    (d.sub hb).1 (d.nonzero b hb) z).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalizedQuadraticTrivialization_square
