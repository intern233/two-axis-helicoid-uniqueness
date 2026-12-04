import TwoAxisHelicoid.PaperSpinSaddleJetCycle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle CategoryTheory
open scoped Topology
variable {X:Type} [TopologicalSpace X]

theorem spin_two_circles_join_at_saddle {a b c d:X} (p:Path a b) (q:Path b c) (u:Path c d) (v:Path d a)
    (east:Path b a) (west:Path d c) :
    geometricLoopHomologyClass (p.trans east)+geometricLoopHomologyClass (u.trans west) -
      geometricLoopHomologyClass (((q.symm.trans east).trans v.symm).trans west)=geometricLoopHomologyClass ((p.trans q).trans (u.trans v)) := by
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  simp only [map_sub,map_add,generalLoopClass_opcycles,generalPathEdgeClass_trans,generalPathEdgeClass_symm]
  abel

theorem spin_one_circle_splits_at_saddle {a b c d:X} (p:Path a b) (q:Path b c) (u:Path c d) (v:Path d a)
    (east:Path b c) (west:Path d a) :
    geometricLoopHomologyClass (((p.trans east).trans u).trans west) -
      (geometricLoopHomologyClass (q.symm.trans east)+geometricLoopHomologyClass (v.symm.trans west))=geometricLoopHomologyClass ((p.trans q).trans (u.trans v)) := by
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  simp only [map_sub,map_add,generalLoopClass_opcycles,generalPathEdgeClass_trans,generalPathEdgeClass_symm]
  abel

def spinCorrectedPathValue (χ:geometricSingularH1 X ⟶ spinCoefficient) {a:X} (p:Path a a):ZMod 2 :=
  χ (geometricLoopHomologyClass p)+1

theorem spin_saddle_odd_local_loop_preserves_reconnection (χ:geometricSingularH1 X ⟶ spinCoefficient)
    {a b c d:X} (p:Path a b) (q:Path b c) (u:Path c d) (v:Path d a)
    (odd:χ (geometricLoopHomologyClass ((p.trans q).trans (u.trans v)))=1) :
    (∀ (east:Path b a) (west:Path d c),
      spinCorrectedPathValue χ (p.trans east)+spinCorrectedPathValue χ (u.trans west)=
        spinCorrectedPathValue χ (((q.symm.trans east).trans v.symm).trans west)) ∧
    (∀ (east:Path b c) (west:Path d a),
      spinCorrectedPathValue χ (((p.trans east).trans u).trans west)=
        spinCorrectedPathValue χ (q.symm.trans east)+spinCorrectedPathValue χ (v.symm.trans west)) := by
  have tw:(1:ZMod 2)+1=0 := by decide
  constructor
  · intro east west
    have eq:=congrArg χ (spin_two_circles_join_at_saddle p q u v east west)
    rw [map_sub,map_add,odd,sub_eq_iff_eq_add] at eq
    unfold spinCorrectedPathValue
    rw [show ∀ x y:ZMod 2,x+1+(y+1)=x+y+(1+1) from by intros;abel,tw,add_zero,eq,add_comm]
  · intro east west
    have eq:=congrArg χ (spin_one_circle_splits_at_saddle p q u v east west)
    rw [map_sub,map_add,odd,sub_eq_iff_eq_add] at eq
    unfold spinCorrectedPathValue
    rw [eq]
    abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_odd_local_loop_preserves_reconnection
