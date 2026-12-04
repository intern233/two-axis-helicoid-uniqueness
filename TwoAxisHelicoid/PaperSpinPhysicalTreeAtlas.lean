import TwoAxisHelicoid.PaperSpinTreeBoundaryRelabel
import TwoAxisHelicoid.PaperSpinReindexPhysicalSphere
import TwoAxisHelicoid.PaperSpinRealTreeSeamMerge

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped Manifold ContDiff
variable {Y V P:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
structure SpinPhysicalTreeAtlas (Y V P:Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] (owner:P→V) (flip:P→P) (U:Set P) where
  part:V→Set Y
  rim:P→Set Y
  block:∀v,SpinMarkedPhysicalBlock (spinTreeVertexPort owner v) (part v) rim
  same:∀p∈U,rim (flip p)=rim p
  intersect:∀v w,v≠w→∀y∈part v,y∈part w→∃p∈U,owner p=v ∧ owner (flip p)=w ∧ y∈rim p

namespace SpinPhysicalTreeAtlas
variable {owner:P→V} {flip:P→P} {U:Set P} (A:SpinPhysicalTreeAtlas Y V P owner flip U)
def body (K:Set V):Set Y:={y | ∃v∈K,y∈A.part v}

theorem body_one (v:V):A.body {v}=A.part v:=by ext y;simp [body]
theorem body_add (K:Set V) (v:V):A.body (insert v K)=A.body K∪A.part v:=by
  ext y;constructor
  · rintro ⟨w,(rfl|m),h⟩
    · exact Or.inr h
    · exact Or.inl ⟨w,m,h⟩
  · rintro (⟨w,h,m⟩|h)
    · exact ⟨w,mem_insert_of_mem _ h,m⟩
    · exact ⟨v,mem_insert _ _,h⟩
variable (inv:Involutive flip) {K:Set V} {L:Set P} (tr:SpinPortGrowth owner flip K L)
    (p:P) (old:owner p∈K) (fresh:owner (flip p)∉K)

include inv tr fresh in
theorem seam_of_contact (induced:∀q∈U,owner q∈insert (owner (flip p)) K → owner (flip q)∈insert (owner (flip p)) K→q∈insert p (insert (flip p) L)):
    A.body K∩A.part (owner (flip p))⊆A.rim p:=by
  rintro y ⟨⟨v,vk,part⟩,other⟩
  have ne:v≠owner (flip p):=fun e=>fresh (e ▸ vk)
  obtain ⟨q,qu,qv,qw,yq⟩:=A.intersect v _ ne y part other
  have prev:owner q∈K:=qv.symm ▸ vk
  have hit:=induced q qu (mem_insert_of_mem _ prev) (Or.inl qw)
  have eq:=tr.only_join inv fresh hit prev qw
  exact eq ▸ yq

include inv tr old fresh in
theorem merge_step [T2Space Y]
    (left:SpinMarkedPhysicalBlock (spinTreeBoundary owner K L) (A.body K) A.rim)
    (chosen:p∈U)
    (induced:∀q∈U,owner q∈insert (owner (flip p)) K → owner (flip q)∈insert (owner (flip p)) K→q∈insert p (insert (flip p) L)):
    Nonempty (SpinMarkedPhysicalBlock (spinTreeBoundary owner (insert (owner (flip p)) K) (insert p (insert (flip p) L)))
      (A.body (insert (owner (flip p)) K)) A.rim):=by
  let w:=owner (flip p)
  let right:=A.block w
  let i:=spinTreeJoinLeft tr inv p old fresh
  let j:=spinTreeJoinRight (owner:=owner) (flip:=flip) p
  let B:SpinTwoSphericalPieces Y (spinTreeBoundary owner K L) (spinTreeVertexPort owner w):={
    A:=left.block, B:=right.block, c:=left.chart, d:=right.chart, i:=i, j:=j,
    leftTarget:=left.target, rightTarget:=right.target,
    shared:=(right.ports j).trans ((A.same p chosen).trans (left.ports i).symm),
    onlySeam:=by rw [left.piece,right.piece,left.ports i];exact A.seam_of_contact inv tr p fresh induced}
  obtain ⟨C,c,ct,part,lp,rp⟩:=B.realize_merged_block
  obtain ⟨e,pe⟩:=spinTreeBoundary_step tr inv p old fresh
  apply spin_mark_physical_block C c ct e
  · apply part.trans
    change spinSphericalPiece left.block left.chart∪spinSphericalPiece right.block right.chart=A.body _
    rw [left.piece,right.piece,A.body_add]
  · intro k
    apply Eq.trans _ (congrArg A.rim (pe k)).symm
    rcases k with k|k
    · exact (lp k).trans (left.ports k.1)
    · exact (rp k).trans (right.ports k.1)
end SpinPhysicalTreeAtlas
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalTreeAtlas.merge_step
