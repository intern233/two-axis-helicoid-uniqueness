import TwoAxisHelicoid.PaperSpinHalfOpenSegmentTrace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function CategoryTheory
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

namespace SpinSmoothSegment
theorem two_segment_circle (P Q:SpinSmoothSegment Y) (m:P.Matches Q) (n:Q.Matches P)
    (sp:P.simple) (sq:Q.simple) (pq:Disjoint P.halfSupport Q.halfSupport):
    ∃u:SpinEmbeddedCircle Y,range u.curve.map=P.support∪Q.support ∧
      (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1 u.curve.tangentClass=P.tangentEdge+Q.tangentEdge :=by
  obtain ⟨u,h,e⟩:=(P.join Q m).close_simple (matches_after_join m (matches_before_join n m)) (P.simple_join Q m sp sq pq)
  exact ⟨u,h.trans (P.join_support Q m),e.trans (P.joined_tangent_edge Q m)⟩

theorem four_segment_circle (P Q R S:SpinSmoothSegment Y) (m:P.Matches Q) (n:Q.Matches R) (o:R.Matches S) (w:S.Matches P)
    (sp:P.simple) (sq:Q.simple) (sr:R.simple) (ss:S.simple)
    (pq:Disjoint P.halfSupport Q.halfSupport) (pr:Disjoint P.halfSupport R.halfSupport) (ps:Disjoint P.halfSupport S.halfSupport)
    (qr:Disjoint Q.halfSupport R.halfSupport) (qs:Disjoint Q.halfSupport S.halfSupport) (rs:Disjoint R.halfSupport S.halfSupport):
    ∃u:SpinEmbeddedCircle Y,range u.curve.map=(P.support∪Q.support)∪(R.support∪S.support) ∧
      (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1 u.curve.tangentClass=
        (P.tangentEdge+Q.tangentEdge)+(R.tangentEdge+S.tangentEdge) :=by
  have sep:Disjoint (P.join Q m).halfSupport (R.join S o).halfSupport:=by
    rw [half_join,half_join]
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨pr,ps⟩,disjoint_union_right.mpr ⟨qr,qs⟩⟩
  obtain ⟨u,h,e⟩:=two_segment_circle (P.join Q m) (R.join S o) (matches_after_join m (matches_before_join n o))
    (matches_after_join o (matches_before_join w m)) (P.simple_join Q m sp sq pq) (R.simple_join S o sr ss rs) sep
  rw [join_support,join_support] at h
  rw [joined_tangent_edge,joined_tangent_edge] at e
  exact ⟨u,h,e⟩
end SpinSmoothSegment
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSmoothSegment.four_segment_circle
