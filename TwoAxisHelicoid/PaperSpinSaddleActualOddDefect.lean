import TwoAxisHelicoid.PaperSpinCoordinateGermJet
import TwoAxisHelicoid.PaperSpinSaddleSegmentCycles
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Bundle Manifold SmoothPlanarSpin Complex CategoryTheory
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_saddle_inner_edge_from_chart (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {a e R:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2)
    (disk:c.target=ball 0 R) (small:7*a<R) (i n:Bool) {A B:c.target × PuncturedComplexSpinFiber} (w:Path A B)
    (exact:∀t:unitInterval,((w t).1.val,(w t).2.val)=
      (if n then -(spinSaddleAxisJet a e i (3*a*(2*t.val-1))) else spinSaddleAxisJet a e i (3*a*(2*t.val-1)))) :
    (spinSaddleInnerSegment c ap ep ea disk small i n).tangentEdge=generalPathEdgeClass (w.map (spinCoordinateTangentInsertion c).continuous) :=by
  apply generalPathEdgeClass_congr_points
  intro t
  rw [affineCurveSegment_apply]
  simp only [mul_zero,zero_add]
  have ht:t.val*(6*a)∈Icc 0 (6*a):=⟨mul_nonneg t.2.1 (by positivity),mul_le_of_le_one_left (by positivity) t.2.2⟩
  refine spin_saddle_inner_true_jet c ap ep ea disk small i n _ ht (w t).1 (w t).2 ?_
  rw [show -(3*a)+t.val*(6*a)=3*a*(2*t.val-1) by ring]
  exact exact t

variable (E : Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

theorem spin_actual_saddle_tangent_defect_is_odd (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {a e R:ℝ}
    (ap:0<a) (ep:0<e) (ea:e≤a^2) (disk:c.target=ball 0 R) (small:7*a<R):
    let H:=spinSaddleInnerSegment c ap ep ea disk small
    ∃d:geometricSingularH1 (SurfaceNonzeroTangent Y),surfaceTangentSpinCharacter E μ sq d=1 ∧
      (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1 d=
        ((H true false).tangentEdge+(H true true).tangentEdge)-((H false false).tangentEdge+(H false true).tangentEdge) :=by
  intro H
  obtain ⟨_,_,_,_,p,q,u,v,pp,qq,uu,vv,odd⟩:=spin_saddle_four_jets_have_odd_cycle E μ sq c ap ep ea small disk
  let F:=spinCoordinateTangentInsertion c
  have wp:=spin_saddle_inner_edge_from_chart c ap ep ea disk small true false p pp
  have wu:=spin_saddle_inner_edge_from_chart c ap ep ea disk small true true u uu
  have wq: (H false false).tangentEdge=generalPathEdgeClass (q.symm.map F.continuous) :=by
    apply spin_saddle_inner_edge_from_chart
    intro t
    have eq:=qq (unitInterval.symm t)
    change _=spinSaddleNegativeJet a e (-(3*a*(2*(1-t.val)-1))) at eq
    rw [show -(3*a*(2*(1-t.val)-1))=3*a*(2*t.val-1) by ring] at eq
    exact eq
  have wv:(H false true).tangentEdge=generalPathEdgeClass (v.symm.map F.continuous) :=by
    apply spin_saddle_inner_edge_from_chart
    intro t
    have eq:=vv (unitInterval.symm t)
    change _= -spinSaddleNegativeJet a e (-(3*a*(2*(1-t.val)-1))) at eq
    rw [show -(3*a*(2*(1-t.val)-1))=3*a*(2*t.val-1) by ring] at eq
    exact eq
  change (H false false).tangentEdge=generalPathEdgeClass (q.map F.continuous).symm at wq
  change (H false true).tangentEdge=generalPathEdgeClass (v.map F.continuous).symm at wv
  rw [generalPathEdgeClass_symm] at wq wv
  refine ⟨_,odd,?_⟩
  dsimp only [H] at wq wv ⊢
  rw [wp,wu,wq,wv,generalLoopClass_opcycles]
  simp only [Path.map_trans,generalPathEdgeClass_trans,F]
  abel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_saddle_tangent_defect_is_odd
