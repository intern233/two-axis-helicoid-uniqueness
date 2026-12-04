import TwoAxisHelicoid.PaperSpinRealGraphLocalContraction
import TwoAxisHelicoid.PaperGeometricTangentRescaling
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
open scoped Topology
namespace SpinTwoRealLines
variable {X:Type} [TopologicalSpace X] (G:SpinTwoRealLines X)

def realSegment (a b:ℝ) : Path a b where
  toFun := heightSegment a b
  continuous_toFun:=by unfold heightSegment;fun_prop
  source':=by simp [heightSegment]
  target':=by simp [heightSegment]

def sheetPath (i:Bool) (a b:ℝ) : Path (G.sheet i a) (G.sheet i b) :=
  (realSegment a b).map (G.sheet i).continuous

def potential (o:ℝ) (i:Bool) (a:ℝ) := generalPathEdgeClass (G.sheetPath i o a)

theorem sheetPath_edge (o:ℝ) (i:Bool) (a b:ℝ) :
    generalPathEdgeClass (G.sheetPath i a b)=G.potential o i b-G.potential o i a := by
  have h:=generalPathEdgeClass_homotopic ((SimplyConnectedSpace.paths_homotopic
    ((realSegment o a).trans (realSegment a b)) (realSegment o b)).map (G.sheet i))
  rw [Path.map_trans,generalPathEdgeClass_trans] at h
  exact eq_sub_of_add_eq' h

theorem origin_potential (o:ℝ) (i:Bool) : G.potential o i o=0 := by
  apply Eq.trans _ (generalPathEdgeClass_refl (G.sheet i o))
  apply generalPathEdgeClass_congr_points
  intro t
  change G.sheet i (heightSegment o o t)=G.sheet i o
  congr 1;unfold heightSegment;ring

def generatorSpan (o:ℝ) := Submodule.span (ZMod 2)
    (range (fun e : ↥(G.vertices.erase o)=>G.potential o false (e:ℝ)-G.potential o true (e:ℝ)))

theorem difference_mem (o t:ℝ) {i j:Bool} (h:G.sheet i t=G.sheet j t) :
    G.potential o i t-G.potential o j t∈G.generatorSpan o := by
  classical
  by_cases same : i=j
  · simp [same]
  by_cases base : t=o
  · simp [base,G.origin_potential]
  have mem : t∈G.vertices.erase o := Finset.mem_erase.mpr ⟨base,G.meets_of_sheets same h⟩
  have gen : G.potential o false t-G.potential o true t∈G.generatorSpan o := Submodule.subset_span ⟨⟨t,mem⟩,rfl⟩
  cases i <;> cases j <;> first | contradiction | exact gen | simpa only [neg_sub] using (G.generatorSpan o).neg_mem gen

end SpinTwoRealLines
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinTwoRealLines.sheetPath_edge
#print axioms TwoAxisHelicoid.Paper.SpinTwoRealLines.difference_mem
