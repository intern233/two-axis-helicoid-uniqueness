import TwoAxisHelicoid.PaperSpinRealGraphEdgePotentials
import TwoAxisHelicoid.PaperSpinSquareEdgeBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
open scoped Topology
namespace SpinTwoRealLines
variable {X:Type} [TopologicalSpace X] [T2Space X] (G:SpinTwoRealLines X)

def pointPotential (o:ℝ) (x:X) := G.potential o (G.side x) (G.projection x)

theorem local_edge (o r:ℝ) {x y:X} (p:Path x y)
    (isolated : ∀ t,G.projection (p t)∈G.vertices → G.projection (p t)=r) :
    generalPathEdgeClass p+G.pointPotential o x-G.pointPotential o y∈G.generatorSpan o := by
  obtain ⟨F,form,collapse⟩:=G.local_square p.toContinuousMap r isolated
  have zero (t:unitInterval) : F (0,t)=p t := by rw [form];simp [heightSegment,G.side_eq]
  have one (t:unitInterval) : F (1,t)=G.sheet (G.side (p t)) r := by rw [form];simp [heightSegment]
  let k:=F (1,0)
  let start : Path x k := {toFun t:=F (t,0)
                           continuous_toFun:=F.continuous.comp (continuous_id.prodMk continuous_const)
                           source':=(zero 0).trans p.source
                           target':=rfl}
  let finish : Path y k := {toFun t:=F (t,1)
                            continuous_toFun:=F.continuous.comp (continuous_id.prodMk continuous_const)
                            source':=(zero 1).trans p.target
                            target':=collapse 1}
  have bound:=spinSquarePathBoundary F p finish start (Path.refl k) zero (fun _=>rfl) (fun _=>rfl) collapse
  have st : generalPathEdgeClass start=generalPathEdgeClass (G.sheetPath (G.side x) (G.projection x) r) :=
    generalPathEdgeClass_congr_points fun t=>by change F (t,0)=_; rw [form];simp only [Path.coe_toContinuousMap,p.source];rfl
  have en : generalPathEdgeClass finish=generalPathEdgeClass (G.sheetPath (G.side y) (G.projection y) r) :=
    generalPathEdgeClass_congr_points fun t=>by change F (t,1)=_; rw [form];simp only [Path.coe_toContinuousMap,p.target];rfl
  have same : G.sheet (G.side x) r=G.sheet (G.side y) r := by
    have a:=one 0
    have b:=one 1
    rw [p.source] at a
    rw [p.target] at b
    exact a.symm.trans ((collapse 1).symm.trans b)
  rw [en,st,generalPathEdgeClass_refl,add_zero,G.sheetPath_edge o,G.sheetPath_edge o] at bound
  convert G.difference_mem o r same using 1
  unfold pointPotential
  linear_combination (norm:=abel) bound

end SpinTwoRealLines
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinTwoRealLines.local_edge
