import TwoAxisHelicoid.PaperSpinPhysicalTreeAtlas

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped Manifold ContDiff
variable {Y V P:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y]
    {owner:P→V} {flip:P→P} {U:Set P} (A:SpinPhysicalTreeAtlas Y V P owner flip U) (inv:Involutive flip)
namespace SpinPhysicalTreeAtlas
include inv in
theorem contract_subtree {K:Set V} {L:Set P} (tr:SpinPortGrowth owner flip K L):
    L⊆U → (∀q∈U,owner q∈K → owner (flip q)∈K→q∈L) →
      Nonempty (SpinMarkedPhysicalBlock (spinTreeBoundary owner K L) (A.body K) A.rim):=by
  induction tr with
  | root v=>
    intro _ _
    rw [spinTreeRootBoundary,A.body_one]
    exact ⟨A.block v⟩
  | @attach K L tr p old fresh ih=>
    intro lu exact'
    have before:L⊆U:=fun q h=>lu (Or.inr (Or.inr h))
    have induced:∀q∈U,owner q∈K → owner (flip q)∈K→q∈L:=by
      intro q qu a b
      have ql:=exact' q qu (mem_insert_of_mem _ a) (mem_insert_of_mem _ b)
      exact tr.earlier_edges inv fresh ▸ (show q∈{s∈insert p (insert (flip p) L) | owner s∈K ∧ owner (flip s)∈K} from ⟨ql,a,b⟩)
    obtain ⟨prev⟩:=ih before induced
    exact A.merge_step inv tr p old fresh prev (lu (Or.inl rfl)) exact'

include inv in
theorem contract_tree (tr:SpinPortGrowth owner flip univ U):
    Nonempty (SpinMarkedPhysicalBlock Uᶜ (A.body univ) A.rim):=by
  have h:=A.contract_subtree inv tr Subset.rfl (fun _ h _ _=>h)
  have eq:spinTreeBoundary owner univ U=Uᶜ:=by ext x;simp [spinTreeBoundary]
  rwa [eq] at h
end SpinPhysicalTreeAtlas
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalTreeAtlas.contract_tree
