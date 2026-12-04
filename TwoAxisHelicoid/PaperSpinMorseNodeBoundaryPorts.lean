import TwoAxisHelicoid.PaperSpinSurfacePortIncidence
import TwoAxisHelicoid.PaperSpinSewnBoundaryRegularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S)

abbrev SpinMorseModelAssembly.AllPorts:=Σup:Bool,A.Ports up
def SpinMorseModelAssembly.seamTrace (p:A.AllPorts):Set Y:=range (A.sideEval p.2.1 p.1 p.2.2)
def SpinMorseModelAssembly.VertexPorts (v:A.Vertex):= {p:A.AllPorts // A.portNode p.2=v}
def SpinMorseModelAssembly.nodeLevelBoundary (v:A.Vertex):Set Y:={y:Y | y∈A.node v ∧ |S.morse.height y-v.1.mid|=v.1.width}

instance SpinMorseModelAssembly.finiteVertexPorts (v:A.Vertex):Finite (A.VertexPorts v):=by
  unfold SpinMorseModelAssembly.VertexPorts
  infer_instance

theorem SpinMorseModelAssembly.seamTrace_connected (p:A.AllPorts):IsConnected (A.seamTrace p):=
  isConnected_range (A.sideEval_continuous p.2.1 p.1 p.2.2)

theorem SpinMorseModelAssembly.seamTrace_closed (p:A.AllPorts):IsClosed (A.seamTrace p):=
  (isCompact_range (A.sideEval_continuous p.2.1 p.1 p.2.2)).isClosed

theorem SpinMorseModelAssembly.port_subset_boundary (p:A.AllPorts):A.seamTrace p⊆A.nodeLevelBoundary (A.portNode p.2):=by
  rintro _ ⟨q,rfl⟩
  refine ⟨A.portNode_mem p.2 q,?_⟩
  change |S.morse.height (A.sideEval p.2.1 p.1 p.2.2 q)-p.2.1.mid|=p.2.1.width
  rw [A.sideEval_level,p.2.1.wall_eq,add_sub_cancel_left]
  have absWall (w:ℝ) (pos:0<w) (b:Bool):|spinWallValue w b|=w:=by cases b <;> simp [spinWallValue,abs_of_pos pos]
  exact absWall _ p.2.1.positive _

theorem SpinMorseModelAssembly.vertexPorts_cover (v:A.Vertex):
    (⋃p:A.VertexPorts v,A.seamTrace p.1)=A.nodeLevelBoundary v:=by
  ext y
  constructor
  · intro h
    obtain ⟨p,m⟩:=mem_iUnion.mp h
    exact p.2 ▸ A.port_subset_boundary p.1 m
  · rintro ⟨yn,bnd⟩
    have onWall:∃b:Bool,S.morse.height y=v.1.wall b:=by
      rcases le_or_gt 0 (S.morse.height y-v.1.mid) with pos|neg
      · rw [abs_of_nonneg pos] at bnd
        exact ⟨true,by rw [v.1.wall_eq];change _=v.1.mid+v.1.width;linarith⟩
      · rw [abs_of_neg neg] at bnd
        exact ⟨false,by rw [v.1.wall_eq];change _=v.1.mid+(-v.1.width);linarith⟩
    obtain ⟨b,fy⟩:=onWall
    obtain ⟨⟨i,q⟩,eq⟩:y∈range (fun u:Σ _:A.FaceIndex v.1 b,OrientationCircle=>A.sideEval v.1 b u.1 u.2):=A.sideEval_range v.1 b ▸ fy
    let p:A.Ports b:=⟨v.1,i⟩
    have y0:y∈A.node (A.portNode p):=eq ▸ A.portNode_mem p q
    have node:A.portNode p=v:=congrArg (Sigma.mk v.1) (A.node_same_interval y0 yn)
    exact mem_iUnion.mpr ⟨⟨⟨b,p⟩,node⟩,q,eq⟩

theorem SpinMorseModelAssembly.vertexPorts_apart (v:A.Vertex) (p q:A.VertexPorts v) (ne:p≠q):
    Disjoint (A.seamTrace p.1) (A.seamTrace q.1):=by
  apply disjoint_left.mpr
  rintro y ⟨a,ha⟩ ⟨b,hb⟩
  apply ne
  apply Subtype.ext
  obtain ⟨⟨up,T,i⟩,pi⟩:=p
  obtain ⟨⟨down,U,j⟩,qj⟩:=q
  have eq:T=U:=congrArg Sigma.fst (pi.trans qj.symm)
  subst U
  have wall:T.wall up=T.wall down:=(A.sideEval_level T up i a).symm.trans ((congrArg S.morse.height (ha.trans hb.symm)).trans (A.sideEval_level T down j b))
  have ud:up=down:=by cases up <;> cases down <;> first | rfl | exact False.elim (T.2.1.ne wall) | exact False.elim (T.2.1.ne wall.symm)
  subst down
  have si:(A.sideHomeo T up) ⟨i,a⟩=(A.sideHomeo T up) ⟨j,b⟩:=Subtype.ext (ha.trans hb.symm)
  have ij:i=j:=congrArg Sigma.fst ((A.sideHomeo T up).injective si)
  subst j;rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.vertexPorts_cover
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.vertexPorts_apart
