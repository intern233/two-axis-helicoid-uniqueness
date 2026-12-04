import TwoAxisHelicoid.PaperSpinSphericalCutAssembly

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {I J:Type}

def SpinHoledSphere.relabelBy (B:SpinHoledSphere I) (e:I≃J):SpinHoledSphere J where
  disk j:=B.disk (e.symm j)
  cut j:=B.cut (e.symm j)
  positive _:=B.positive _
  margin _:=B.margin _
  apart _ _ ne:=B.apart _ _ (fun eq=>ne (e.symm.injective eq))

theorem SpinHoledSphere.relabel_core (B:SpinHoledSphere I) (e:I≃J):(B.relabelBy e).core=B.core:=by
  change (⋃j:J,B.openHole (e.symm j))ᶜ=_
  have un:(⋃j:J,B.openHole (e.symm j))=⋃i:I,B.openHole i:=by
    ext y;constructor
    · intro h;obtain ⟨j,m⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨e.symm j,m⟩
    · intro h;obtain ⟨i,m⟩:=mem_iUnion.mp h;exact mem_iUnion.mpr ⟨e i,(e.symm_apply_apply i).symm ▸ m⟩
  rw [un];rfl

theorem SpinHoledSphere.relabel_circle (B:SpinHoledSphere I) (e:I≃J) (j:J):(B.relabelBy e).circle j=B.circle (e.symm j):=rfl

structure SpinMarkedPhysicalBlock {Y P:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] (T:Set P) (A:Set Y) (port:P→Set Y) where
  block:SpinHoledSphere T
  chart:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞
  target:block.core⊆chart.target
  piece:spinSphericalPiece block chart=A
  ports:∀p:T,spinSphericalPort block chart p=port p.1

theorem spin_mark_physical_block {Y P:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {T:Set P} {A:Set Y} {port:P→Set Y}
    (B:SpinHoledSphere I) (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞) (ct:B.core⊆c.target)
    (e:I≃T) (piece:spinSphericalPiece B c=A) (ports:∀i,spinSphericalPort B c i=port (e i).1):
    Nonempty (SpinMarkedPhysicalBlock T A port):=by
  refine ⟨B.relabelBy e,c,?_,?_,?_⟩
  · rw [B.relabel_core e];exact ct
  · change c.symm '' (B.relabelBy e).core=_
    rw [B.relabel_core e];exact piece
  · intro p
    change c.symm '' B.circle (e.symm p)=port p.1
    exact (ports (e.symm p)).trans (congrArg (fun q:↥T=>port q.1) (e.apply_symm_apply p))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_mark_physical_block
