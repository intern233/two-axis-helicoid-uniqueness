import TwoAxisHelicoid.PaperSpinSphereConformalAutomorphisms
import TwoAxisHelicoid.PaperSpinHolomorphicDiskParameters
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold
local notation "Cp" => 𝓘(ℂ,ℂ)

def spinMaximalAnalyticChart {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (c:OpenPartialHomeomorph Y ℂ) (hc:c∈IsManifold.maximalAtlas Cp ω Y):PartialDiffeomorph Cp Cp Y ℂ ω where
  toPartialEquiv:=c.toPartialEquiv
  open_source:=c.open_source
  open_target:=c.open_target
  contMDiffOn_toFun _ hx:=(contMDiffAt_of_mem_maximalAtlas hc hx).contMDiffWithinAt
  contMDiffOn_invFun _ hz:=(contMDiffAt_symm_of_mem_maximalAtlas hc hz).contMDiffWithinAt

namespace SpinRiemannSphere

def invertBihol:SpinRiemannSphere≃ₘ^ω⟮Cp,Cp⟯SpinRiemannSphere where
  toEquiv:=inversion.toEquiv
  contMDiff_toFun:=inversion_hol
  contMDiff_invFun:=inversion_hol

def shiftBihol (a:ℂ):SpinRiemannSphere≃ₘ^ω⟮Cp,Cp⟯SpinRiemannSphere where
  toEquiv:=(translate a).toEquiv
  contMDiff_toFun:=translate_hol a
  contMDiff_invFun:=by
    apply (translate_hol (-a)).congr
    intro p
    cases p using OnePoint.rec with
    | infty=>rfl
    | coe z=>exact congrArg finite (show z+(-a)=z-a from rfl)

def affineParameter (a:ℂ):PartialDiffeomorph Cp Cp SpinRiemannSphere ℂ ω:=
  (shiftBihol (-a)).toPartialDiffeomorph.trans (spinMaximalAnalyticChart plane plane_maximal)

def exteriorParameter (a:ℂ):PartialDiffeomorph Cp Cp SpinRiemannSphere ℂ ω:=
  (shiftBihol (-a)).toPartialDiffeomorph.trans (spinMaximalAnalyticChart pole pole_maximal)

theorem affine_target (a z:ℂ):z∈(affineParameter a).target:=⟨mem_univ _,mem_univ _⟩
theorem exterior_target (a z:ℂ):z∈(exteriorParameter a).target:=⟨⟨mem_univ _,mem_univ _⟩,mem_univ _⟩

theorem affine_parameter_inverse (a z:ℂ):(affineParameter a).symm z=finite (z+a):=by
  exact congrArg finite (show z-(-a)=z+a from sub_neg_eq_add ..)

theorem exterior_parameter_inverse_zero (a:ℂ):(exteriorParameter a).symm 0=infinity:=by
  change (translate (-a)).symm (inversion (finite 0))=_
  rw [inversion_zero];rfl

theorem exterior_parameter_inverse {z:ℂ} (a:ℂ) (nz:z≠0):
    (exteriorParameter a).symm z=finite (z⁻¹+a):=by
  change (translate (-a)).symm (inversion (finite z))=_
  rw [finite_inversion nz]
  exact congrArg finite (sub_neg_eq_add ..)

def affineDisk (a:ℂ) (r:ℝ) (rp:0<r):SpinParamDisk SpinRiemannSphere:=
  .ofHolomorphic (affineParameter a) rp (fun z _=>affine_target a z)

def exteriorDisk (a:ℂ) (r:ℝ) (rp:0<r):SpinParamDisk SpinRiemannSphere:=
  .ofHolomorphic (exteriorParameter a) rp (fun z _=>exterior_target a z)

end SpinRiemannSphere
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinRiemannSphere.affineDisk
#print axioms TwoAxisHelicoid.Paper.SpinRiemannSphere.exteriorDisk
