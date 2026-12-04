import TwoAxisHelicoid.PaperSpinSurfaceModelAssembly
import TwoAxisHelicoid.PaperSpinFiniteClosedNerve

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric SimpleGraph
open scoped Manifold ContDiff

def spinModelNodeSet (k:SpinMorsePlaneKind) {I:Type} (d:ℝ) : Option I→Set (SpinMorseModelParameter k I d)
  | none=>range Sum.inr
  | some i=>range (fun p:OrientationCircle × Icc (-d) d=>Sum.inl (⟨i,p.1⟩,p.2))

theorem spinModelNodeSet_compact (k:SpinMorsePlaneKind) {I:Type} {d:ℝ} (small:k=.saddle → d<1/4) (i:Option I) :
    IsCompact (spinModelNodeSet k d i) := by
  cases i with
  | none=>
    let _ : CompactSpace (k.region d):=isCompact_iff_compactSpace.mp (spinMorsePlane_compact k small)
    exact isCompact_range continuous_inr
  | some j=>
    have c:Continuous (fun q:OrientationCircle=>(⟨j,q⟩:Σ _:I,OrientationCircle)):=continuous_sigmaMk (σ:=fun _:I=>OrientationCircle) (i:=j)
    exact isCompact_range (continuous_inl.comp ((c.comp continuous_fst).prodMk continuous_snd))

theorem spinModelNodeSet_cover (k:SpinMorsePlaneKind) {I:Type} (d:ℝ) (p:SpinMorseModelParameter k I d) :
    ∃i:Option I,p∈spinModelNodeSet k d i:=by
  rcases p with ⟨⟨i,q⟩,t⟩|z
  · exact ⟨some i,(q,t),rfl⟩
  · exact ⟨none,z,rfl⟩

theorem spinModelNodeSet_label {k:SpinMorsePlaneKind} {I:Type} {d:ℝ} {p:SpinMorseModelParameter k I d} {i j:Option I}
    (a:p∈spinModelNodeSet k d i) (b:p∈spinModelNodeSet k d j) : i=j := by
  cases i <;> cases j <;> obtain ⟨x,rfl⟩:=a <;> obtain ⟨y,e⟩:=b
  · rfl
  · cases e
  · cases e
  · exact congrArg some (congrArg (fun q:SpinSaddleCylinders I d=>q.1.1) (Sum.inl.inj e)).symm

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S)

def SpinMorseModelAssembly.Vertex :=
  Σ T:S.Interval,{i:Option (A.chart T).index // (spinModelNodeSet (A.chart T).kind T.width i).Nonempty}

instance SpinMorseModelAssembly.finiteVertex : Finite A.Vertex:=by
  let _ (T:S.Interval):Finite (A.chart T).index:=(A.chart T).finite_index
  unfold SpinMorseModelAssembly.Vertex
  infer_instance

variable [T2Space Y]

def SpinMorseModelAssembly.node (v:A.Vertex):Set Y:=
  (fun p:A.Piece v.1=>A.realize ⟨v.1,p⟩) '' spinModelNodeSet (A.chart v.1).kind v.1.width v.2.1

theorem SpinMorseModelAssembly.node_compact (v:A.Vertex):IsCompact (A.node v):=by
  have h:(A.chart v.1).kind=.saddle → v.1.width<1/4:=fun eq=>by linarith [(A.chart v.1).small_saddle eq,A.positive v.1]
  exact (spinModelNodeSet_compact _ h v.2.1).image (continuous_subtype_val.comp (A.slabChart v.1).continuous)

theorem SpinMorseModelAssembly.node_cover (y:Y):∃v:A.Vertex,y∈A.node v:=by
  obtain ⟨⟨T,p⟩,rfl⟩:=A.realize_quotient.surjective y
  obtain ⟨i,m⟩:=spinModelNodeSet_cover (A.chart T).kind T.width p
  exact ⟨⟨T,⟨i,p,m⟩⟩,p,m,rfl⟩

theorem SpinMorseModelAssembly.node_same_interval {T:S.Interval} {i j:{a:Option (A.chart T).index // (spinModelNodeSet (A.chart T).kind T.width a).Nonempty}}
    {y:Y} (mi:y∈A.node ⟨T,i⟩) (mj:y∈A.node ⟨T,j⟩) : i=j := by
  obtain ⟨x,h,rfl⟩:=mi
  obtain ⟨z,m,e⟩:=mj
  have eq:z=x:=A.realize_injective_on_piece T e
  subst z
  exact Subtype.ext (spinModelNodeSet_label h m)

def SpinMorseModelAssembly.graph : SimpleGraph A.Vertex:=spinFiniteClosedNerve A.node

theorem SpinMorseModelAssembly.graph_connected [ConnectedSpace Y]:A.graph.Connected:=
  spinFiniteClosedNerve_connected A.node (fun v=>(A.node_compact v).isClosed) (fun v=>v.2.2.image _) A.node_cover

theorem SpinMorseModelAssembly.adjacent_intervals {v w:A.Vertex} (edge:A.graph.Adj v w):
    v.1.hi=w.1.lo ∨ w.1.hi=v.1.lo := by
  obtain ⟨ne,y,vp,wp⟩:=edge
  have neq:v.1≠w.1:=by
    obtain ⟨T,i⟩:=v
    obtain ⟨U,j⟩:=w
    rintro rfl
    exact ne (congrArg (Sigma.mk T) (A.node_same_interval vp wp))
  obtain ⟨p,_,hp⟩:=vp
  obtain ⟨q,_,hq⟩:=wp
  exact (A.realize_common_boundary neq (hp.trans hq.symm)).imp And.left And.left

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.graph_connected
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.adjacent_intervals
