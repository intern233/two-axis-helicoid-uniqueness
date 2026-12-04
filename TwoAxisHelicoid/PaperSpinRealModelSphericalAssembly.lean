import TwoAxisHelicoid.PaperSpinRealModelSphereBlocks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric Complex
open scoped ContDiff Manifold

def spinModelPairedPort (g:ℕ):((v:SpinModelVertex g)×SpinModelPort g v)→((v:SpinModelVertex g)×SpinModelPort g v)
  | ⟨.inl s,i⟩=>⟨.inr i,s⟩
  | ⟨.inr i,s⟩=>⟨.inl s,i⟩

theorem spinModelPair_twice (g:ℕ):Function.Involutive (spinModelPairedPort g):=by
  rintro ⟨s,i⟩
  cases s <;> rfl

def spinModelPortEquiv (g:ℕ):((v:SpinModelVertex g)×SpinModelPort g v)≃((v:SpinModelVertex g)×SpinModelPort g v):=
  (spinModelPair_twice g).toPerm _

def spinModelBlockCover (g:ℕ):SpinSphericalCutAssembly (SpinOddBranchModel.standardReal g).Curve (SpinModelVertex g) (SpinModelPort g):=by
  refine { block:=spinModelBlock g
           chart:=spinModelSphereChart g
           target:=?_
           cover:=?_
           pairing:=spinModelPortEquiv g
           twice:=spinModelPair_twice g
           distinct:=?_
           circles:=?_
           overlap:=?_ }
  · rintro (s|(_|j))
    · exact spin_core_piece_target g s
    · change (spinModelTerminalBlock g).core⊆(spinTerminalSphereChart g).target
      rw [spinModelTerminalBlock_core];exact spin_terminal_piece_target g
    · change spinModelPairBlock.core⊆(spinFinitePairChart g j j.isLt).sphereChart.target
      rw [spinModelPairBlock_core];exact spin_finite_piece_target g j
  · intro y
    rcases spinModelPieces_cover g y with ⟨s,h⟩|⟨j,h⟩|h
    · exact ⟨.inl s,h⟩
    · exact ⟨.inr (some j),spinModelBlock_edge_piece g (some j) ▸ h⟩
    · exact ⟨.inr none,spinModelBlock_edge_piece g none ▸ h⟩
  · rintro ⟨s,i⟩;cases s <;> exact fun h=>by cases h
  · rintro ⟨s,i⟩
    cases s with
    | inl s=>exact (spinModelBlock_core_port g s i).trans (spinModelBlock_edge_port g s i).symm
    | inr j=>exact (spinModelBlock_edge_port g i j).trans (spinModelBlock_core_port g i j).symm
  · intro v w ne p a b
    cases v with
    | inl s=>
      cases w with
      | inl t=>exact False.elim (Set.disjoint_left.mp (spinModelCore_disjoint g (fun st=>ne (congrArg Sum.inl st))) a b)
      | inr i=>
        have mem:p∈spinSignedPhysicalPort g s i:=spinModelCoreEdge_intersection g s i ▸ ⟨a,spinModelBlock_edge_piece g i ▸ b⟩
        exact ⟨i,rfl,spinModelBlock_core_port g s i ▸ mem⟩
    | inr i=>
      cases w with
      | inl s=>
        have mem:p∈spinSignedPhysicalPort g s i:=spinModelCoreEdge_intersection g s i ▸ ⟨b,spinModelBlock_edge_piece g i ▸ a⟩
        exact ⟨s,rfl,spinModelBlock_edge_port g s i ▸ mem⟩
      | inr j=>
        exact False.elim (Set.disjoint_left.mp (spinModelEdge_disjoint g (fun ij=>ne (congrArg Sum.inr ij)))
          (spinModelBlock_edge_piece g i ▸ a) (spinModelBlock_edge_piece g j ▸ b))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinModelBlockCover
