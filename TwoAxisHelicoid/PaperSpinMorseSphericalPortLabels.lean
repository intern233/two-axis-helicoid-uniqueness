import TwoAxisHelicoid.PaperSpinSphericalCylinderVertex
import TwoAxisHelicoid.PaperSpinConnectedCutLabelEquiv
import TwoAxisHelicoid.PaperSpinSphericalCircleTopology
import TwoAxisHelicoid.PaperSpinMorseDirectedSeams

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S)

theorem SpinMorseSphericalVertex.labels (v:A.Vertex) (N:SpinMorseSphericalVertex A v):∃e:N.index≃A.VertexPorts v,
    ∀j,spinSphericalPort N.block N.chart j=A.seamTrace (e j).1:=by
  let _ : Finite N.index := N.finite_index
  exact spin_cut_boundary_label_equiv (fun j:N.index=>spinSphericalPort N.block N.chart j) (fun p:A.VertexPorts v=>A.seamTrace p.1) (spinSphericalPort_closed N.block N.chart N.target)
    (fun p=>A.seamTrace_closed p.1) (spinSphericalPort_connected N.block N.chart N.target)
    (fun p=>A.seamTrace_connected p.1) (spinSphericalPort_apart N.block N.chart N.target) (A.vertexPorts_apart v)
    (N.boundary.trans (A.vertexPorts_cover v).symm)

def SpinMorseModelAssembly.flattenPorts : (Σv:A.Vertex,A.VertexPorts v) ≃ A.AllPorts where
  toFun p:=p.2.1
  invFun p:=⟨A.portNode p.2,⟨p,rfl⟩⟩
  left_inv:=by rintro ⟨v,⟨p,rfl⟩⟩;rfl
  right_inv:=by intro p;rfl

def SpinMorseModelAssembly.reverseEquiv : A.AllPorts ≃ A.AllPorts :=
  ⟨A.reversePort,A.reversePort,A.reverse_twice,A.reverse_twice⟩

variable [Nonempty Y]
def SpinMorseModelAssembly.vertexSphere (v:A.Vertex):SpinMorseSphericalVertex A v:=(A.everySphericalVertex v).some
def SpinMorseModelAssembly.vertexSphereLabels (v:A.Vertex):(A.vertexSphere v).index≃A.VertexPorts v:=((A.vertexSphere v).labels A v).choose
def SpinMorseModelAssembly.allSphereLabels : (Σv:A.Vertex,(A.vertexSphere v).index) ≃ A.AllPorts:=
  (Equiv.sigmaCongrRight A.vertexSphereLabels).trans A.flattenPorts

theorem SpinMorseModelAssembly.physicalSphereLabel (p:Σv:A.Vertex,(A.vertexSphere v).index):
    spinSphericalPort (A.vertexSphere p.1).block (A.vertexSphere p.1).chart p.2=A.seamTrace (A.allSphereLabels p):=
  ((A.vertexSphere p.1).labels A p.1).choose_spec p.2

theorem SpinMorseModelAssembly.labelVertex (p:Σv:A.Vertex,(A.vertexSphere v).index):A.portNode (A.allSphereLabels p).2=p.1:=
  (A.vertexSphereLabels p.1 p.2).2

theorem SpinMorseModelAssembly.inverseLabelVertex (p:A.AllPorts):(A.allSphereLabels.symm p).1=A.portNode p.2:=rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMorseModelAssembly.physicalSphereLabel
