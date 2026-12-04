import TwoAxisHelicoid.PaperSpinSmallLinearJetExtension
import Mathlib.Topology.Connected.Clopen
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
abbrev SpinPlaneLinearEquiv:=ℂ≃L[ℝ]ℂ

theorem SpinRealizedLinearJet.inverse {R:ℝ} {T:SpinPlaneLinearEquiv} (h:SpinRealizedLinearJet R T.toContinuousLinearMap):
    SpinRealizedLinearJet R T.symm.toContinuousLinearMap:=by
  obtain ⟨H,near,off⟩:=h
  have h0:H 0=0:=near.self_of_nhds.trans (map_zero _)
  have inv0:H.symm 0=0:=(congrArg (fun z=>H.symm z) h0.symm).trans (H.symm_apply_apply 0)
  have ht:Tendsto H.symm (𝓝 0) (𝓝 0):=by simpa only [inv0] using (H.symm.continuous.continuousAt (x:=0)).tendsto
  refine ⟨H.symm,?_,?_⟩
  · filter_upwards [ht near] with z hz
    apply T.injective
    exact hz.symm.trans ((H.apply_symm_apply z).trans (T.apply_symm_apply z).symm)
  · intro z hz
    apply H.injective
    exact (H.apply_symm_apply z).trans (off z hz).symm

/-- Realizability of compactly supported prescribed linear germs propagates
along any continuous path of nonsingular matrices. -/
theorem spin_linear_jet_path_transport {A:Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {R:ℝ} (rp:0<R) (P:A→SpinPlaneLinearEquiv) (cP:Continuous (fun t=>(P t).toContinuousLinearMap))
    (a:A) (start:SpinRealizedLinearJet R (P a).toContinuousLinearMap) (b:A):
    SpinRealizedLinearJet R (P b).toContinuousLinearMap := by
  let S:Set A:={t | SpinRealizedLinearJet R (P t).toContinuousLinearMap}
  have loc (p:A):∀ᶠ t in 𝓝 p,SpinRealizedLinearJet R (P p).toContinuousLinearMap ↔ SpinRealizedLinearJet R (P t).toContinuousLinearMap:=by
    let D:=fun t=>(P p).symm.trans (P t)
    have continuity:Continuous (fun t=>(D t).toContinuousLinearMap):=by
      change Continuous (fun t=>(P t).toContinuousLinearMap.comp (P p).symm.toContinuousLinearMap)
      exact cP.clm_comp continuous_const
    have idp:(D p).toContinuousLinearMap=ContinuousLinearMap.id ℝ ℂ:=by ext z;exact (P p).apply_symm_apply z
    have lim:Tendsto (fun t=>(D t).toContinuousLinearMap) (𝓝 p) (𝓝 (ContinuousLinearMap.id ℝ ℂ)):=by
      simpa only [idp] using (continuity.continuousAt (x:=p)).tendsto
    filter_upwards [lim (spin_linear_extensions_near_identity rp)] with t h
    constructor
    · intro hp
      have z:=h.comp hp
      have eq:(D t).toContinuousLinearMap.comp (P p).toContinuousLinearMap=(P t).toContinuousLinearMap:=by
        ext v
        exact congrArg (P t) ((P p).symm_apply_apply v)
      exact eq ▸ z
    · intro ht
      have z:=h.inverse.comp ht
      have eq:(D t).symm.toContinuousLinearMap.comp (P t).toContinuousLinearMap=(P p).toContinuousLinearMap:=by
        ext v
        exact congrArg (P p) ((P t).symm_apply_apply v)
      exact eq ▸ z
  have op:IsOpen S:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [loc x] with t h using h.mp hx
  have anti:IsOpen Sᶜ:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [loc x] with t h using fun m=>hx (h.mpr m)
  have cl:IsClopen S:=⟨isOpen_compl_iff.mp anti,op⟩
  have full: S=univ:=(isClopen_iff.mp cl).resolve_left (show S.Nonempty from ⟨a,start⟩).ne_empty
  exact (show b∈S from full ▸ mem_univ b)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_linear_jet_path_transport
