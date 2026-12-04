import TwoAxisHelicoid.PaperSpinTrimmedSphereData
import TwoAxisHelicoid.PaperSpinConcentricAnnularSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {I Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
namespace SpinHoledSphere
variable (A:SpinHoledSphere I) (c:PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞)

def annularChart (i:I):PartialDiffeomorph Rp Rp Y SpinRiemannSphere ∞:=
  c.trans ((A.disk i).chart.trans (spinUnderlyingRealChart (spinMaximalAnalyticChart SpinRiemannSphere.plane SpinRiemannSphere.plane_maximal)).symm)

theorem annular_inverse_image (i:I) (S:Set ℂ):
    (A.annularChart c i).symm '' (SpinRiemannSphere.finite '' S)=c.symm '' ((A.disk i).chart.symm '' S):=by
  rw [image_image,image_image];rfl



theorem annular_target (target:A.core⊆c.target) (i:I) {t:ℝ} (hr:A.cut i<t) (ht:t<(A.disk i).radius):
    (spinConcentricAnnulus (A.positive i) hr).core⊆(A.annularChart c i).target:=by
  rw [spinConcentricAnnulus_core]
  rintro _ ⟨z,hz,rfl⟩
  have zd:z∈(A.disk i).chart.target:=(A.disk i).domain (by rw [mem_closedBall,dist_zero_right];exact hz.2.trans ht.le)
  exact ⟨⟨(SpinRiemannSphere.plane_source _).mpr (OnePoint.coe_ne_infty _),zd⟩,target (A.disk_annulus_core i hz.1 (hz.2.trans ht.le))⟩

theorem annular_piece (i:I) {t:ℝ} (hr:A.cut i<t):
    spinSphericalPiece (spinConcentricAnnulus (A.positive i) hr) (A.annularChart c i)=c.symm '' A.collarShell i t:=by
  rw [spinSphericalPiece,spinConcentricAnnulus_core,A.annular_inverse_image];rfl

theorem annular_inner_port (i:I) {t:ℝ} (hr:A.cut i<t):
    spinSphericalPort (spinConcentricAnnulus (A.positive i) hr) (A.annularChart c i) false=spinSphericalPort A c i:=by
  rw [spinSphericalPort,spinConcentricAnnulus_circle,A.annular_inverse_image];rfl

theorem annular_outer_port (i:I) {t:ℝ} (hr:A.cut i<t) (ht:t<(A.disk i).radius):
    spinSphericalPort (spinConcentricAnnulus (A.positive i) hr) (A.annularChart c i) true=spinSphericalPort (A.trimHole i hr ht) c i:=by
  rw [spinSphericalPort,spinConcentricAnnulus_circle,A.annular_inverse_image]
  exact congrArg (fun u=>c.symm '' ((A.disk i).chart.symm '' sphere 0 u)) (A.trim_cut i hr ht).symm

end SpinHoledSphere
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.annular_target
#print axioms TwoAxisHelicoid.Paper.SpinHoledSphere.annular_outer_port
