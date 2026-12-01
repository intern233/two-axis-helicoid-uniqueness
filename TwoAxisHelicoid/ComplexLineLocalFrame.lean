import TwoAxisHelicoid.PaperComplexLineRootExtension

/-! A genuine local trivialization of the original total space from a
continuous nonzero local frame. The topology and fiber vector spaces are
retained; no replacement by a coordinate-label bundle occurs. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology
set_option maxHeartbeats 1800000
variable {B : Type*} [TopologicalSpace B] (E : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
variable (e : Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → B))
  [e.IsLinear ℂ] (r : ∀ b,E b)

def lineFrameCoordinate (b:B) (v:E b) : ℂ := (e ⟨b,v⟩).2/(e ⟨b,r b⟩).2

omit [VectorBundle ℂ ℂ E] in
theorem lineFrameCoordinate_den_ne {b:B} (hb:b∈e.baseSet) (hr:r b≠0) :
    (e ⟨b,r b⟩).2≠0 := by
  let A:=e.continuousLinearEquivAt ℂ b hb
  exact fun h=>hr (A.injective (h.trans (map_zero A).symm))

omit [VectorBundle ℂ ℂ E] in
theorem lineFrameCoordinate_spec {b:B} (hb:b∈e.baseSet) (hr:r b≠0) (v:E b) :
    lineFrameCoordinate E e r b v • r b=v := by
  let A:=e.continuousLinearEquivAt ℂ b hb
  apply A.injective
  rw [map_smul]
  exact div_mul_cancel₀ (A v) (lineFrameCoordinate_den_ne E e r hb hr)

omit [VectorBundle ℂ ℂ E] in
theorem lineFrameCoordinate_smul_root {b:B} (hb:b∈e.baseSet) (hr:r b≠0) (z:ℂ) :
    lineFrameCoordinate E e r b (z • r b)=z := by
  unfold lineFrameCoordinate
  rw [(e.linear ℂ hb).map_smul]
  exact mul_div_cancel_right₀ z (lineFrameCoordinate_den_ne E e r hb hr)

variable (U:Set B) (hU:IsOpen U) (hsub:U⊆e.baseSet)
  (hr:∀ b∈U,r b≠0)
  (hc:∀ b∈U,ContinuousAt (fun y=>(⟨y,r y⟩:Bundle.TotalSpace ℂ E)) b)

omit [VectorBundle ℂ ℂ E] in
include hc hr hsub in
theorem lineFrameCoordinate_continuousAt {v:Bundle.TotalSpace ℂ E} (hv:v.1∈U) :
    ContinuousAt (fun w:Bundle.TotalSpace ℂ E=>lineFrameCoordinate E e r w.1 w.2) v := by
  have hp:ContinuousAt (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → B) v:=
    (FiberBundle.continuous_proj ℂ E).continuousAt
  exact (e.continuousAt (e.mem_source.mpr (hsub hv))).snd.div
    ((show ContinuousAt e (⟨v.1,r v.1⟩:Bundle.TotalSpace ℂ E) from
      e.continuousAt (e.mem_source.mpr (hsub hv))).comp
        (f:=fun w:Bundle.TotalSpace ℂ E=>(⟨w.1,r w.1⟩:Bundle.TotalSpace ℂ E))
        ((hc v.1 hv).comp hp)).snd
    (lineFrameCoordinate_den_ne E e r (hsub hv) (hr v.1 hv))

def lineFrameTrivialization :
    Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → B) where
  toFun v:=(v.1,lineFrameCoordinate E e r v.1 v.2)
  invFun p:=⟨p.1,p.2 • r p.1⟩
  source:=Bundle.TotalSpace.proj ⁻¹' U
  target:=U×ˢ univ
  map_source' v hv:=⟨hv,mem_univ _⟩
  map_target' p hp:=hp.1
  left_inv' v hv:=by
    change (⟨v.1,lineFrameCoordinate E e r v.1 v.2 • r v.1⟩:Bundle.TotalSpace ℂ E)=v
    rw [lineFrameCoordinate_spec E e r (hsub hv) (hr v.1 hv)]
  right_inv' p hp:=by
    change (p.1,lineFrameCoordinate E e r p.1 (p.2 • r p.1))=p
    rw [lineFrameCoordinate_smul_root E e r (hsub hp.1) (hr p.1 hp.1)]
  open_source:=hU.preimage (FiberBundle.continuous_proj ℂ E)
  open_target:=hU.prod isOpen_univ
  continuousOn_toFun:=by
    intro v hv
    exact ((FiberBundle.continuous_proj ℂ E).continuousAt.prodMk
      (lineFrameCoordinate_continuousAt E e r U hsub hr hc hv)).continuousWithinAt
  continuousOn_invFun:=by
    intro p hp
    exact ((complexLineScale_continuous E).continuousAt.comp
      (continuousAt_snd.prodMk ((hc p.1 hp.1).comp continuousAt_fst))).continuousWithinAt
  baseSet:=U
  open_baseSet:=hU
  source_eq:=rfl
  target_eq:=rfl
  proj_toFun _ _:=rfl

instance lineFrameTrivialization_linear :
    (lineFrameTrivialization E e r U hU hsub hr hc).IsLinear ℂ where
  linear b hb:=by
    change IsLinearMap ℂ (fun v:E b=>lineFrameCoordinate E e r b v)
    constructor
    · intro v w
      unfold lineFrameCoordinate
      rw [(e.linear ℂ (hsub hb)).map_add,add_div]
    · intro z v
      unfold lineFrameCoordinate
      rw [(e.linear ℂ (hsub hb)).map_smul]
      exact mul_div_assoc z _ _

theorem lineFrameTrivialization_root (b:B) (hb:b∈U) :
    (lineFrameTrivialization E e r U hU hsub hr hc) ⟨b,r b⟩=(b,1) := by
  change (b,lineFrameCoordinate E e r b (r b))=(b,1)
  congr 1
  unfold lineFrameCoordinate
  exact div_self (lineFrameCoordinate_den_ne E e r (hsub hb) (hr b hb))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.lineFrameTrivialization
