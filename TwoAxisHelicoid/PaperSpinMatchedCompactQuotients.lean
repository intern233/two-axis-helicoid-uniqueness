import TwoAxisHelicoid.PaperSpinSaddleCutPresentation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function

def spinMatchedQuotientMap {P X Z:Type*} {q:P→X} (onto:Surjective q) (r:P→Z) (x:X) : Z :=
  r (onto x).choose

theorem spinMatchedQuotientMap_apply {P X Z:Type*} {q:P→X} (onto:Surjective q) {r:P→Z}
    (same:∀i j,q i=q j → r i=r j) (p:P) : spinMatchedQuotientMap onto r (q p)=r p :=
  same _ _ (onto (q p)).choose_spec

def spinMatchedQuotientHomeomorph {P X Z:Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Z]
    {q:P→X} {r:P→Z} (left:IsQuotientMap q) (right:IsQuotientMap r) (same:∀i j,q i=q j ↔ r i=r j) : X ≃ₜ Z :=
  let F:=spinMatchedQuotientMap left.surjective r
  let G:=spinMatchedQuotientMap right.surjective q
  let Fq (p:P) : F (q p)=r p:=spinMatchedQuotientMap_apply left.surjective (fun i j=>(same i j).mp) _
  let Gr (p:P) : G (r p)=q p:=spinMatchedQuotientMap_apply right.surjective (fun i j=>(same i j).mpr) _
  {toFun:=F,invFun:=G,
   left_inv x:=by obtain ⟨p,rfl⟩:=left.surjective x;exact (congrArg G (Fq p)).trans (Gr p),
   right_inv z:=by obtain ⟨p,rfl⟩:=right.surjective z;exact (congrArg F (Gr p)).trans (Fq p),
   continuous_toFun:=left.continuous_iff.mpr ((funext Fq : F ∘ q=r) ▸ right.continuous),
   continuous_invFun:=right.continuous_iff.mpr ((funext Gr : G ∘ r=q) ▸ left.continuous)}

theorem spinMatchedQuotientHomeomorph_apply {P X Z:Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Z]
    {q:P→X} {r:P→Z} (left:IsQuotientMap q) (right:IsQuotientMap r) (same:∀i j,q i=q j ↔ r i=r j) (p:P) :
    spinMatchedQuotientHomeomorph left right same (q p)=r p :=
  spinMatchedQuotientMap_apply left.surjective (fun i j=>(same i j).mp) p
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMatchedQuotientHomeomorph
