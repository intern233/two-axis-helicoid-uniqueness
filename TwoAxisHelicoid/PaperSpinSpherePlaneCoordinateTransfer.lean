import TwoAxisHelicoid.PaperSpinCenteredSphereDisks

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Sp" => SpinRiemannSphere

def spinPlaneToFiniteChart:PartialDiffeomorph Rp Rp ℂ Sp ∞:=(SpinRiemannSphere.affineDisk 0 1 one_pos).chart.symm

theorem spinPlaneToFiniteChart_apply (z:ℂ):spinPlaneToFiniteChart z=SpinRiemannSphere.finite z:=by
  change (SpinRiemannSphere.affineParameter 0).symm z=_
  rw [SpinRiemannSphere.affine_parameter_inverse,add_zero]

theorem spinPlaneToFiniteChart_source (z:ℂ):z∈spinPlaneToFiniteChart.source:=SpinRiemannSphere.affine_target 0 z

theorem spinPlaneToFiniteChart_read (z:ℂ):spinPlaneToFiniteChart.symm (SpinRiemannSphere.finite z)=z:=by
  rw [←spinPlaneToFiniteChart_apply];exact spinPlaneToFiniteChart.left_inv (spinPlaneToFiniteChart_source z)

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
def spinSphericalPlaneChart (c:PartialDiffeomorph Rp Rp Y ℂ ∞) (D:ℂ≃ₘ^∞⟮Rp,Rp⟯ℂ):PartialDiffeomorph Rp Rp Y Sp ∞:=
  c.trans (D.toPartialDiffeomorph.trans spinPlaneToFiniteChart)

theorem spinSphericalPlaneChart_inverse (c:PartialDiffeomorph Rp Rp Y ℂ ∞) (D:ℂ≃ₘ^∞⟮Rp,Rp⟯ℂ) (z:ℂ):
    (spinSphericalPlaneChart c D).symm (SpinRiemannSphere.finite (D z))=c.symm z:=by
  change c.symm (D.symm (spinPlaneToFiniteChart.symm (SpinRiemannSphere.finite (D z))))=_
  rw [spinPlaneToFiniteChart_read,D.symm_apply_apply]

theorem spinSphericalPlaneChart_target (c:PartialDiffeomorph Rp Rp Y ℂ ∞) (D:ℂ≃ₘ^∞⟮Rp,Rp⟯ℂ) {U:Set ℂ} (inc:U⊆c.target):
    (fun z:ℂ=>SpinRiemannSphere.finite (D z)) '' U⊆(spinSphericalPlaneChart c D).target:=by
  rintro _ ⟨z,hz,rfl⟩
  have mem:SpinRiemannSphere.finite (D z)∈spinPlaneToFiniteChart.target:=spinPlaneToFiniteChart_apply (D z) ▸ spinPlaneToFiniteChart.map_source (spinPlaneToFiniteChart_source (D z))
  refine ⟨⟨mem,trivial⟩,?_⟩
  change D.symm (spinPlaneToFiniteChart.symm (SpinRiemannSphere.finite (D z)))∈c.target
  rw [spinPlaneToFiniteChart_read,D.symm_apply_apply];exact inc hz

theorem spinSphericalPlaneChart_image (c:PartialDiffeomorph Rp Rp Y ℂ ∞) (D:ℂ≃ₘ^∞⟮Rp,Rp⟯ℂ) (U:Set ℂ):
    (spinSphericalPlaneChart c D).symm '' ((fun z:ℂ=>SpinRiemannSphere.finite (D z)) '' U)=c.symm '' U:=by
  rw [←image_comp]
  exact image_congr (fun z _=>spinSphericalPlaneChart_inverse c D z)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSphericalPlaneChart_image
