import TwoAxisHelicoid.PaperSpinBoundaryWallNeighbors

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Manifold ContDiff
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {S:SpinMorseBandSchedule Y} [T2Space Y] (A:SpinMorseModelAssembly S)

def SpinMorseModelAssembly.portLabel {T:S.Interval} {up:Bool} (i:A.FaceIndex T up):Option (A.chart T).index:=Sum.elim some (fun _=>none) i

omit [T2Space Y] in
theorem SpinMorseModelAssembly.portLabel_mem (T:S.Interval) (up:Bool) (i:A.FaceIndex T up) (q:OrientationCircle):
    spinModelFaceEval T.positive (A.planeFace T up) i q∈spinModelNodeSet (A.chart T).kind T.width (A.portLabel i):=by
  cases i with
  | inl i=>exact ⟨(q,⟨spinWallValue T.width up,spinWallValue_mem T.positive up⟩),rfl⟩
  | inr j=>exact ⟨_,rfl⟩

def SpinMorseModelAssembly.portNode {up:Bool} (p:A.Ports up):A.Vertex:=
  ⟨p.1,⟨A.portLabel p.2,_,A.portLabel_mem p.1 up p.2 0⟩⟩

theorem SpinMorseModelAssembly.portNode_mem {up:Bool} (p:A.Ports up) (q:OrientationCircle):
    A.sideEval p.1 up p.2 q∈A.node (A.portNode p):=⟨_,A.portLabel_mem p.1 up p.2 q,rfl⟩

theorem SpinMorseModelAssembly.portEdge_adj (p:A.Ports true):A.graph.Adj (A.portNode p) (A.portNode (A.paired p)):=by
  have neq:p.1≠A.nextWall p:=fun h=>(show p.1.lo<p.1.hi from p.1.2.1).ne ((congrArg SpinMorseBandSchedule.Interval.lo h).trans (A.nextWall_eq p).symm)
  have y:=A.sew_circle (A.nextWall_eq p) p.2 0
  refine ⟨fun e=>neq (congrArg Sigma.fst e),A.sideEval p.1 true p.2 0,A.portNode_mem p 0,?_⟩
  rw [←y]
  exact A.portNode_mem (A.paired p) _

theorem SpinMorseModelAssembly.incidence_of_meeting {T U:S.Interval} (wall:T.hi=U.lo)
    {i:{j:Option (A.chart T).index // (spinModelNodeSet (A.chart T).kind T.width j).Nonempty}}
    {j:{n:Option (A.chart U).index // (spinModelNodeSet (A.chart U).kind U.width n).Nonempty}}
    {y:Y} (yt:y∈A.node ⟨T,i⟩) (yu:y∈A.node ⟨U,j⟩) :
    ∃p:A.Ports true,A.portNode p=⟨T,i⟩ ∧ A.portNode (A.paired p)=⟨U,j⟩ ∧ ∃q:OrientationCircle,A.sideEval p.1 true p.2 q=y:=by
  have lo:S.morse.height y∈Icc T.lo T.hi:=by obtain ⟨p,_,rfl⟩:=yt;exact (A.slabChart T p).2
  have hi:S.morse.height y∈Icc U.lo U.hi:=by obtain ⟨p,_,rfl⟩:=yu;exact (A.slabChart U p).2
  have fy:S.morse.height y=T.hi:=le_antisymm lo.2 (wall ▸ hi.1)
  obtain ⟨⟨label,q⟩,hit⟩:y∈range (fun u:Σ _:A.FaceIndex T true,OrientationCircle=>A.sideEval T true u.1 u.2):=A.sideEval_range T true ▸ fy
  let p:A.Ports true:=⟨T,label⟩
  have mp:y∈A.node (A.portNode p):=hit ▸ A.portNode_mem p q
  have endp:A.paired p=⟨U,spinCircleUnionPermutation (A.sew wall) label⟩:=A.paired_over wall label
  have me:=A.portNode_mem (A.paired p) (spinCircleUnionComponent (A.sew wall) label q)
  rw [endp] at me
  change A.sideEval U false (spinCircleUnionPermutation (A.sew wall) label) (spinCircleUnionComponent (A.sew wall) label q) ∈ _ at me
  refine ⟨p,congrArg (Sigma.mk T) (A.node_same_interval mp yt),?_,q,hit⟩
  rw [endp]
  exact congrArg (Sigma.mk U) (A.node_same_interval ((A.sew_circle wall label q).trans hit ▸ me) yu)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.incidence_of_meeting
