import TwoAxisHelicoid.PaperSpinMorseSphericalPortLabels

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Manifold Bundle
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] {S:SpinMorseBandSchedule Y} (A:SpinMorseModelAssembly S) [Nonempty Y]

def SpinMorseModelAssembly.spherePairing:(Σv:A.Vertex,(A.vertexSphere v).index)≃(Σv:A.Vertex,(A.vertexSphere v).index):=
  A.allSphereLabels.trans (A.reverseEquiv.trans A.allSphereLabels.symm)

theorem SpinMorseModelAssembly.spherePairing_label (p:Σv:A.Vertex,(A.vertexSphere v).index):
    A.allSphereLabels (A.spherePairing p)=A.reversePort (A.allSphereLabels p):=A.allSphereLabels.apply_symm_apply _

def SpinMorseModelAssembly.sphericalCutAssembly:SpinSphericalCutAssembly Y A.Vertex (fun v=>(A.vertexSphere v).index) where
  block v:=(A.vertexSphere v).block
  chart v:=(A.vertexSphere v).chart
  target v:=(A.vertexSphere v).target
  cover y:=by
    obtain ⟨v,hv⟩:=A.node_cover y
    exact ⟨v,(A.vertexSphere v).piece.symm ▸ hv⟩
  pairing:=A.spherePairing
  twice p:=by
    apply A.allSphereLabels.injective
    rw [A.spherePairing_label,A.spherePairing_label,A.reverse_twice]
  distinct p:=by
    rw [←A.labelVertex p,←A.labelVertex (A.spherePairing p),A.spherePairing_label]
    exact A.opposite_ports _
  circles p:=by
    rw [A.physicalSphereLabel p,A.physicalSphereLabel (A.spherePairing p),A.spherePairing_label,A.reverse_trace]
  overlap v w ne y yv yw:=by
    rw [(A.vertexSphere v).piece] at yv
    rw [(A.vertexSphere w).piece] at yw
    obtain ⟨p,pw,yp⟩:=A.meeting_port ne yv yw
    let j:=(A.vertexSphereLabels v).symm p
    let a:Σv:A.Vertex,(A.vertexSphere v).index:=⟨v,j⟩
    have lab:A.allSphereLabels a=p.1:=congrArg Subtype.val ((A.vertexSphereLabels v).apply_symm_apply p)
    refine ⟨j,?_,?_⟩
    · change (A.spherePairing a).1=w
      rw [←A.labelVertex (A.spherePairing a),A.spherePairing_label,lab];exact pw
    · change y∈spinSphericalPort (A.vertexSphere a.1).block (A.vertexSphere a.1).chart a.2
      rw [A.physicalSphereLabel a,lab];exact yp

variable [CompactSpace Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E:Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)] [∀b,Module ℝ (E b)]
  [∀b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp] (μ:TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

include E μ sq in
omit [Nonempty Y] in
theorem spin_original_surface_has_spherical_cut_cover:
    ∃(V:Type)(J:V→Type),Finite V ∧ (∀v,Finite (J v)) ∧ Nonempty (SpinSphericalCutAssembly Y V J):=by
  obtain ⟨S⟩:=spin_actual_whole_surface_band_schedule E μ sq
  let A:=S.modelAssembly
  exact ⟨A.Vertex,fun v=>(A.vertexSphere v).index,inferInstance,fun v=>(A.vertexSphere v).finite_index,⟨A.sphericalCutAssembly⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_original_surface_has_spherical_cut_cover
