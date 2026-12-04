import TwoAxisHelicoid.PaperSpinFinitePortIdentification
import TwoAxisHelicoid.PaperSpinTerminalPortIdentification
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff

def spinModelEdgePiece (g:ℕ):Option (Fin g)→Set (SpinOddBranchModel.standardReal g).Curve
  | none=>spinModelTerminalPiece g
  | some j=>spinModelFinitePiece g j

theorem spinModelCore_disjoint (g:ℕ) {a b:Bool} (ne:a≠b):Disjoint (spinModelCorePiece g a) (spinModelCorePiece g b):=by
  apply Set.disjoint_left.mpr
  intro p h k
  obtain ⟨q,rfl,c,qa⟩:=(spinModelCorePiece_locus g a _).mp h
  obtain ⟨v,e,_,vb⟩:=(spinModelCorePiece_locus g b _).mp k
  have qv:q=v:=OnePoint.coe_injective e
  subst v
  exact ne ((spin_standard_core_two_sheets g q c).unique qa vb)

theorem spinModelEdge_disjoint (g:ℕ) {i j:Option (Fin g)} (ne:i≠j):
    Disjoint (spinModelEdgePiece g i) (spinModelEdgePiece g j):=by
  have mixed (k:Fin g):Disjoint (spinModelFinitePiece g k) (spinModelTerminalPiece g):=by
    apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨q,rfl,disk⟩:=(spinModelFinitePiece_locus g k _).mp hp
    rcases (spinModelTerminalPiece_locus g _).mp hq with e|⟨v,e,out⟩
    · exact OnePoint.coe_ne_infty q e
    · have qv:q=v:=OnePoint.coe_injective e
      exact out (qv ▸ spinStandardPairInside k.isLt disk)
  cases i with
  | none=>
    cases j with
    | none=>exact False.elim (ne rfl)
    | some j=>exact (mixed j).symm
  | some i=>
    cases j with
    | none=>exact mixed i
    | some j=>
      apply Set.disjoint_left.mpr
      intro p hi hj
      obtain ⟨q,rfl,di⟩:=(spinModelFinitePiece_locus g i _).mp hi
      obtain ⟨v,e,dj⟩:=(spinModelFinitePiece_locus g j _).mp hj
      have qv:q=v:=OnePoint.coe_injective e
      exact Set.disjoint_left.mp (spinStandardPairDisjoint (fun eq=>ne (congrArg some (Fin.ext eq)))) di (qv ▸ dj)

theorem spinModelCoreEdge_intersection (g:ℕ) (s:Bool) (i:Option (Fin g)):
    spinModelCorePiece g s ∩ spinModelEdgePiece g i=spinSignedPhysicalPort g s i:=by
  let B:=SpinOddBranchModel.standardReal g
  let P:=spinCoreSheet g s
  ext p
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨q,rfl,hx,qs⟩:=(spinModelCorePiece_locus g s p).mp h
    have bd:q.val.1∈spinCoreBaseCircle g i:=by
      cases i with
      | none=>
        rcases (spinModelTerminalPiece_locus g _).mp k with no|⟨a,e,out⟩
        · exact False.elim (OnePoint.coe_ne_infty q no)
        · have eq:q=a:=OnePoint.coe_injective e
          exact le_antisymm hx.1 (le_of_not_gt (eq ▸ out))
      | some j=>
        obtain ⟨v,e,disk⟩:=(spinModelFinitePiece_locus g j _).mp k
        have eq:q=v:=OnePoint.coe_injective e
        have no:q.val.1∉ball (spinBranchPairCenter j) (3/4):=fun hit=>hx.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr j.isLt,hit⟩⟩)
        exact le_antisymm (show dist q.val.1 _≤3/4 from eq ▸ disk) (le_of_not_gt no)
    exact ⟨q.val.1,bd,(P.point_inside (P.into q qs)).trans (congrArg B.incl (Subtype.ext (P.recover q qs)))⟩
  · rintro ⟨x,bx,rfl⟩
    have hx:=spinCoreBaseCircle_inside g i bx
    have pq:x∈P.base:=spinStandardCore_within_single_sheets hx
    let q:SpinAffineSheet B.S:=⟨P.param x,P.equation x pq⟩
    have e:P.point x=B.incl q:=P.point_inside pq
    change P.point x∈spinModelCorePiece g s ∧ P.point x∈spinModelEdgePiece g i
    refine ⟨(spinModelCorePiece_locus g s _).mpr ⟨q,e,hx,P.lands x pq⟩,?_⟩
    cases i with
    | none=>exact (spinModelTerminalPiece_locus g _).mpr (Or.inr ⟨q,e,(show dist x _=spinStandardOuterRadius g from bx).not_lt⟩)
    | some j=>exact (spinModelFinitePiece_locus g j _).mpr ⟨q,e,sphere_subset_closedBall bx⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinModelCore_disjoint
#print axioms TwoAxisHelicoid.Paper.spinModelEdge_disjoint
#print axioms TwoAxisHelicoid.Paper.spinModelCoreEdge_intersection
