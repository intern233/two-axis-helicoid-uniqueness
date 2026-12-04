import TwoAxisHelicoid.PaperLocalLogarithmSections
import Mathlib.Topology.Covering.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology
open scoped Topology ContDiff

abbrev punctureLogSpace {ι:Type*} (p:ι→ℂ) :=
  {q:ℂ×(ι→ℂ) // ∀ i,Complex.exp (q.2 i)=q.1-p i}

def punctureLogProjection {ι:Type*} (p:ι→ℂ) (q:punctureLogSpace p) : ℂ:=q.val.1

abbrev punctureLogOverPatch {ι:Type*} (p:ι→ℂ) (o:ℂ) :=
  (punctureLogProjection p) ⁻¹' punctureLogPatch p o

def localLogFiberOrigin {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o)
    (z:punctureLogPatch p o) : punctureLogFiber p z.1 :=
  ⟨fun i=>punctureLogSection p o w i z.1,punctureLogSection_lifts p o w z.2⟩

def logPatchAssemble {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o)
    (u:punctureLogPatch p o × (ι→ℤ)) : punctureLogOverPatch p o :=
  let v:=punctureLogShift p u.1.val (localLogFiberOrigin p o w u.1) u.2
  ⟨⟨(u.1.val,v.1),v.2⟩,u.1.2⟩

def logPatchIndex {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o)
    (q:punctureLogOverPatch p o) : ι→ℤ :=
  let z:punctureLogPatch p o:=⟨q.1.1.1,q.2⟩
  let v:punctureLogFiber p z.1:=⟨q.1.1.2,q.1.2⟩
  (Equiv.ofBijective _ (punctureLogShift_bijective p z.1 (localLogFiberOrigin p o w z))).symm v

theorem logPatchIndex_spec {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o)
    (q:punctureLogOverPatch p o) (i:ι) :
    punctureLogSection p o w i q.1.1.1+(logPatchIndex p o w q i:ℂ)*(2*Real.pi*Complex.I)=q.1.1.2 i := by
  let z:punctureLogPatch p o:=⟨q.1.1.1,q.2⟩
  let v:punctureLogFiber p z.1:=⟨q.1.1.2,q.1.2⟩
  let E:=Equiv.ofBijective _ (punctureLogShift_bijective p z.1 (localLogFiberOrigin p o w z))
  exact congrArg (fun (x:punctureLogFiber p z.1)=>x.1 i) (E.apply_symm_apply v)

theorem logPatchIndex_real {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o)
    (q:punctureLogOverPatch p o) (i:ι) :
    (logPatchIndex p o w q i:ℝ)=((q.1.1.2 i).im-(punctureLogSection p o w i q.1.1.1).im)/(2*Real.pi) := by
  have h:=congrArg Complex.im (logPatchIndex_spec p o w q i)
  simp [Complex.mul_im,Complex.mul_re] at h
  apply (eq_div_iff (by positivity : (2*Real.pi)≠0)).mpr
  linarith

def logCoverPatchEquiv {ι:Type*} (p:ι→ℂ) (o:ℂ) (w:punctureLogFiber p o) :
    punctureLogOverPatch p o ≃ punctureLogPatch p o × (ι→ℤ) where
  toFun q := (⟨q.1.1.1,q.2⟩,logPatchIndex p o w q)
  invFun := logPatchAssemble p o w
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact funext (logPatchIndex_spec p o w q)
  right_inv u := by
    apply Prod.ext
    · rfl
    let E:=Equiv.ofBijective _ (punctureLogShift_bijective p u.1.1 (localLogFiberOrigin p o w u.1))
    exact E.symm_apply_apply u.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.logCoverPatchEquiv
#print axioms TwoAxisHelicoid.Paper.logPatchIndex_real
