import TwoAxisHelicoid.PaperSpinSmoothSegmentEdgeSum
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

namespace SpinSmoothSegment
def halfSupport (P:SpinSmoothSegment Y):Set Y:=P.path '' Ico 0 P.duration
def simple (P:SpinSmoothSegment Y):Prop:=InjOn P.path (Ico 0 P.duration)

theorem half_join (P Q:SpinSmoothSegment Y) (m:P.Matches Q) :
    (P.join Q m).halfSupport=P.halfSupport∪Q.halfSupport :=by
  let T:=P.join Q m
  have sum:T.duration=P.duration+Q.duration:=rfl
  ext y;constructor
  · rintro ⟨t,ht,rfl⟩
    have low:0≤t:=ht.1
    have up:t<P.duration+Q.duration:=ht.2
    by_cases before:t<P.duration
    · exact Or.inl ⟨t,⟨low,before⟩,(P.concat_germ_left Q m before.le).self_of_nhds.symm⟩
    · have after:P.duration≤t:=le_of_not_gt before
      exact Or.inr ⟨t-P.duration,⟨by linarith,by linarith⟩,(P.concat_germ_right Q m after).self_of_nhds.symm⟩
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact ⟨t,⟨ht.1,by change t<T.duration;rw [sum];linarith [ht.2,Q.positive]⟩,(P.concat_germ_left Q m ht.2.le).self_of_nhds⟩
    · refine ⟨P.duration+t,⟨by linarith [ht.1,P.positive],by change P.duration+t<T.duration;rw [sum];linarith [ht.2]⟩,?_⟩
      exact (P.concat_germ_right Q m (show P.duration≤P.duration+t by linarith [ht.1])).self_of_nhds.trans (congrArg Q.path (by ring))

theorem simple_join (P Q:SpinSmoothSegment Y) (m:P.Matches Q) (sp:P.simple) (sq:Q.simple)
    (apart:Disjoint P.halfSupport Q.halfSupport) : (P.join Q m).simple :=by
  let T:=P.join Q m
  have d {t:ℝ} (ht:t∈Ico 0 T.duration) (aft:¬t<P.duration):t-P.duration∈Ico 0 Q.duration:=
    ⟨sub_nonneg.mpr (le_of_not_gt aft),by have endt:t<P.duration+Q.duration:=ht.2;linarith⟩
  have l {t:ℝ} (pre:t<P.duration):T.path t=P.path t:=(P.concat_germ_left Q m pre.le).self_of_nhds
  have r {t:ℝ} (pre:¬t<P.duration):T.path t=Q.path (t-P.duration):=(P.concat_germ_right Q m (le_of_not_gt pre)).self_of_nhds
  intro x hx y hy eq
  change T.path x=T.path y at eq
  by_cases xx:x<P.duration
  · by_cases yy:y<P.duration
    · exact sp ⟨hx.1,xx⟩ ⟨hy.1,yy⟩ ((l xx).symm.trans (eq.trans (l yy)))
    · exfalso
      exact disjoint_left.mp apart ⟨x,⟨hx.1,xx⟩,(l xx).symm⟩ ⟨y-P.duration,d hy yy,(r yy).symm.trans eq.symm⟩
  · by_cases yy:y<P.duration
    · exfalso
      exact disjoint_left.mp apart ⟨y,⟨hy.1,yy⟩,(l yy).symm.trans eq.symm⟩ ⟨x-P.duration,d hx xx,(r xx).symm⟩
    · have same:=sq (d hx xx) (d hy yy) ((r xx).symm.trans (eq.trans (r yy)))
      linarith

theorem close_simple (P:SpinSmoothSegment Y) (m:P.Matches P) (simple:P.simple):
    ∃u:SpinEmbeddedCircle Y,range u.curve.map=P.support ∧
      (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1 u.curve.tangentClass=P.tangentEdge :=by
  obtain ⟨u,sm,ag,img⟩:=P.close m
  exact ⟨⟨u,sm,faithful_closed_parameter simple u ag⟩,img,closed_tangent_edge u sm ag⟩
end SpinSmoothSegment
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSmoothSegment.close_simple
