import TwoAxisHelicoid.PaperSpinPhysicalTreeBoundary

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
variable {P:Type*} (f:P≃P) (inv:Involutive f)

def spinPortOrbit (p:P):Set P:={p,f p}
theorem spinPortOrbit_nonempty (p:P):(spinPortOrbit f p).Nonempty:=⟨p,Or.inl rfl⟩
include inv in
theorem spinPortOrbit_flip (p:P):spinPortOrbit f (f p)=spinPortOrbit f p:=by
  unfold spinPortOrbit
  rw [inv];ext x;simp [or_comm]

def spinOrbitHead (p:P):P:=(spinPortOrbit_nonempty f p).some
theorem spinOrbitHead_eq_or (p:P):spinOrbitHead f p=p ∨ spinOrbitHead f p=f p:=(spinPortOrbit_nonempty f p).some_mem
include inv in
theorem spinOrbitHead_flip (p:P):spinOrbitHead f (f p)=spinOrbitHead f p:=by
  let choose' (S:Set P) (h:S.Nonempty):P:=h.some
  change choose' (spinPortOrbit f (f p)) _=choose' (spinPortOrbit f p) _
  congr 1;exact spinPortOrbit_flip f inv p

def SpinFreeSeam (L:Set P):={p:P // p∉L ∧ spinOrbitHead f p=p}

include inv in
theorem spin_free_seam_split (free:∀p,f p≠p) (L:Set P) (symm:∀p∈L,f p∈L):
    ∃e:(SpinFreeSeam f L × Bool)≃↥(Lᶜ),∀p,e (p,false)=⟨p.1,p.2.1⟩ ∧ (e (p,true)).1=f p.1:=by
  have notmem {p:P} (h:p∉L):f p∉L:=fun m=>h (inv p ▸ symm (f p) m)
  let g (x:SpinFreeSeam f L × Bool):↥(Lᶜ):=if x.2 then ⟨f x.1.1,notmem x.1.2.1⟩ else ⟨x.1.1,x.1.2.1⟩
  have head (p:SpinFreeSeam f L) (b:Bool):spinOrbitHead f (g (p,b)).1=p.1:=by
    cases b
    · exact p.2.2
    · exact (spinOrbitHead_flip f inv p.1).trans p.2.2
  have inj:Injective g:=by
    rintro ⟨x,b⟩ ⟨y,c⟩ eq
    have xy:x=y:=Subtype.ext ((head x b).symm.trans ((congrArg (fun q:↥(Lᶜ)=>spinOrbitHead f q.1) eq).trans (head y c)))
    subst y
    cases b <;> cases c
    · rfl
    · exact False.elim (free x.1 (congrArg Subtype.val eq).symm)
    · exact False.elim (free x.1 (congrArg Subtype.val eq))
    · rfl
  have sur:Surjective g:=by
    intro q
    rcases spinOrbitHead_eq_or f q.1 with a|a
    · exact ⟨(⟨q.1,q.2,a⟩,false),Subtype.ext rfl⟩
    · let p:SpinFreeSeam f L:=⟨f q.1,notmem q.2,(spinOrbitHead_flip f inv q.1).trans a⟩
      exact ⟨(p,true),Subtype.ext (inv q.1)⟩
  exact ⟨Equiv.ofBijective g ⟨inj,sur⟩,fun _=>⟨rfl,rfl⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_free_seam_split
