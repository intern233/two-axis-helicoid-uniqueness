import TwoAxisHelicoid.PaperGeometricTangentRescaling
import Mathlib.Analysis.Convex.Contractible
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
open scoped Topology

/-- The four sides of a continuous square obey the boundary relation in the actual singular edge quotient. -/
theorem spinSquarePathBoundary {X : Type} [TopologicalSpace X] (F:C(unitInterval × unitInterval,X))
    {a b c d:X} (p:Path a b) (q:Path b d) (r:Path a c) (s:Path c d)
    (bp:∀ t,F (0,t)=p t) (bq:∀ t,F (t,1)=q t)
    (br:∀ t,F (t,0)=r t) (bs:∀ t,F (1,t)=s t) :
    generalPathEdgeClass p+generalPathEdgeClass q=generalPathEdgeClass r+generalPathEdgeClass s := by
  let P : Path ((0 : unitInterval),(0 : unitInterval)) ((0 : unitInterval),(1 : unitInterval)) := ⟨⟨fun t=>(0,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩
  let Q : Path ((0 : unitInterval),(1 : unitInterval)) ((1 : unitInterval),(1 : unitInterval)) := ⟨⟨fun t=>(t,1),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩
  let R : Path ((0 : unitInterval),(0 : unitInterval)) ((1 : unitInterval),(0 : unitInterval)) := ⟨⟨fun t=>(t,0),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩
  let S : Path ((1 : unitInterval),(0 : unitInterval)) ((1 : unitInterval),(1 : unitInterval)) := ⟨⟨fun t=>(1,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩
  let _ : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
  have e:=generalPathEdgeClass_homotopic ((SimplyConnectedSpace.paths_homotopic (P.trans Q) (R.trans S)).map F)
  rw [Path.map_trans,Path.map_trans,generalPathEdgeClass_trans,generalPathEdgeClass_trans] at e
  simpa only [generalPathEdgeClass_congr_points (p:=P.map F.continuous) bp,
    generalPathEdgeClass_congr_points (p:=Q.map F.continuous) bq,
    generalPathEdgeClass_congr_points (p:=R.map F.continuous) br,
    generalPathEdgeClass_congr_points (p:=S.map F.continuous) bs] using e
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSquarePathBoundary
