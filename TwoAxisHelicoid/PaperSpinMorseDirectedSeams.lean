import TwoAxisHelicoid.PaperSpinMorseNodeBoundaryPorts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S)

def SpinMorseModelAssembly.reversePort : A.AllPorts → A.AllPorts
  | ⟨true,p⟩=>⟨false,A.portPairing p⟩
  | ⟨false,p⟩=>⟨true,A.portPairing.symm p⟩

theorem SpinMorseModelAssembly.reverse_twice (p:A.AllPorts):A.reversePort (A.reversePort p)=p:=by
  rcases p with ⟨_ | _,p⟩ <;> simp [SpinMorseModelAssembly.reversePort]

theorem SpinMorseModelAssembly.opposite_ports (p:A.AllPorts):A.portNode (A.reversePort p).2≠A.portNode p.2:=by
  obtain ⟨_ | _,p⟩:=p
  · obtain ⟨q,rfl⟩:=A.portPairing.surjective p
    change A.portNode (A.portPairing.symm (A.portPairing q))≠A.portNode (A.paired q)
    rw [Equiv.symm_apply_apply];exact (A.portEdge_adj q).1
  · exact (A.portEdge_adj p).1.symm

theorem SpinMorseModelAssembly.upper_trace (p:A.Ports true):A.seamTrace ⟨true,p⟩=A.seamTrace ⟨false,A.portPairing p⟩:=by
  let w:=A.nextWall_eq p
  let e:=spinCircleUnionComponent (A.sew w) p.2
  ext y
  constructor
  · rintro ⟨q,rfl⟩;exact ⟨e q,A.sew_circle w p.2 q⟩
  · rintro ⟨r,rfl⟩;refine ⟨e.symm r,?_⟩
    have s:=A.sew_circle w p.2 (e.symm r)
    change A.sideEval _ false _ (e (e.symm r))=_ at s
    rw [e.apply_symm_apply] at s;exact s.symm

theorem SpinMorseModelAssembly.reverse_trace (p:A.AllPorts):A.seamTrace p=A.seamTrace (A.reversePort p):=by
  obtain ⟨_ | _,p⟩:=p
  · obtain ⟨q,rfl⟩:=A.portPairing.surjective p
    change _=A.seamTrace ⟨true,A.portPairing.symm (A.portPairing q)⟩
    rw [Equiv.symm_apply_apply];exact (A.upper_trace q).symm
  · exact A.upper_trace p

theorem SpinMorseModelAssembly.meeting_port {v w:A.Vertex} (ne:v≠w) {y:Y} (yv:y∈A.node v) (yw:y∈A.node w):
    ∃p:A.VertexPorts v,A.portNode (A.reversePort p.1).2=w ∧ y∈A.seamTrace p.1:=by
  rcases A.adjacent_intervals (show A.graph.Adj v w from ⟨ne,y,yv,yw⟩) with wall|wall
  · obtain ⟨p,pv,pw,q,hq⟩:=A.incidence_of_meeting wall yv yw
    exact ⟨⟨⟨true,p⟩,pv⟩,pw,q,hq⟩
  · obtain ⟨p,pw,pv,q,hq⟩:=A.incidence_of_meeting wall yw yv
    let a:A.AllPorts:=⟨true,p⟩
    refine ⟨⟨A.reversePort a,pv⟩,?_,?_⟩
    · rw [A.reverse_twice];exact pw
    · rw [←A.reverse_trace a];exact ⟨q,hq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.meeting_port
