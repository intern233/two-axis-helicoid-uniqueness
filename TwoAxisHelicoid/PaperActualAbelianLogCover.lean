import TwoAxisHelicoid.PaperLogCoverPatchEquiv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology
open scoped Topology ContDiff

theorem punctureLogSection_patchContinuous {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) (i:ι) :
    Continuous (fun z:punctureLogPatch p o=>punctureLogSection p o w i z.1) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (punctureLogSection_smooth p o w z.2 i).continuousAt.comp continuous_subtype_val.continuousAt

theorem logPatchBase_continuous {ι:Type*} (p:ι→ℂ) (o:ℂ) :
    Continuous (fun q:punctureLogOverPatch p o=>(⟨q.1.1.1,q.2⟩:punctureLogPatch p o)) := by
  fun_prop

set_option maxHeartbeats 1200000 in
theorem logPatchIndex_continuous {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) :
    Continuous (logPatchIndex p o w) := by
  apply continuous_pi
  intro i
  apply Real.isClosedEmbedding_intCast.isInducing.continuous_iff.mpr
  change Continuous fun q:punctureLogOverPatch p o=>(logPatchIndex p o w q i:ℝ)
  simp_rw [logPatchIndex_real]
  have a:Continuous (fun q:punctureLogOverPatch p o=>(q.1.1.2 i).im):=by fun_prop
  have zc := (punctureLogSection_patchContinuous p o w i).comp (logPatchBase_continuous p o)
  have b := Complex.continuous_im.comp zc
  exact (a.sub b).div_const _

theorem logPatchAssemble_continuous {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) :
    Continuous (logPatchAssemble p o w) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_subtype_val.comp continuous_fst
  · apply continuous_pi
    intro i
    have b:Continuous (fun q:punctureLogPatch p o × (ι→ℤ)=>punctureLogSection p o w i q.1.1):=
      (punctureLogSection_patchContinuous p o w i).comp continuous_fst
    have j:Continuous (fun q:punctureLogPatch p o × (ι→ℤ)=>(q.2 i:ℂ)):=by fun_prop
    exact b.add (j.mul continuous_const)

def logCoverPatchHomeomorph {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) :
    punctureLogOverPatch p o ≃ₜ punctureLogPatch p o × (ι→ℤ) where
  toEquiv:=logCoverPatchEquiv p o w
  continuous_toFun:=(logPatchBase_continuous p o).prodMk (logPatchIndex_continuous p o w)
  continuous_invFun:=logPatchAssemble_continuous p o w

/-- The simultaneous logarithm space of a finitely punctured plane is a
genuine covering, with explicit evenly covered neighborhoods and integer sheets. -/
theorem punctureLogProjection_isCoveringMapOn {ι:Type*} [Finite ι] (p:ι→ℂ) :
    IsCoveringMapOn (punctureLogProjection p) {z:ℂ | ∀i,z≠p i} := by
  intro o away
  let w:punctureLogFiber p o:=⟨fun i=>Complex.log (o-p i),fun i=>Complex.exp_log (sub_ne_zero.mpr (away i))⟩
  have c:Continuous (punctureLogProjection p):=continuous_fst.comp continuous_subtype_val
  have cov:IsEvenlyCovered (punctureLogProjection p) o (ι→ℤ):=
    ⟨inferInstance,punctureLogPatch p o,punctureLogPatch_center p away,punctureLogPatch_open p o,
      (punctureLogPatch_open p o).preimage c,logCoverPatchHomeomorph p o w,fun _=>rfl⟩
  exact cov.to_isEvenlyCovered_preimage

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.logCoverPatchHomeomorph
#print axioms TwoAxisHelicoid.Paper.punctureLogProjection_isCoveringMapOn
