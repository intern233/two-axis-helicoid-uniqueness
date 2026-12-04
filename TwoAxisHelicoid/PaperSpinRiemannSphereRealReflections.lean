import TwoAxisHelicoid.PaperSpinCompactifiedLogPolarMap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff ComplexConjugate
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "R2" => ℝ × ℝ

def SpinRiemannSphere.conjugation:SpinRiemannSphere≃ₜSpinRiemannSphere:=Complex.conjCLE.toHomeomorph.onePointCongr

theorem SpinRiemannSphere.conjugation_pole (w:ℂ):
    pole (conjugation (pole.symm w))=conj w:=by
  by_cases zero:w=0
  · subst w
    change plane (inversion (conjugation (inversion (finite 0))))=conj 0
    rw [inversion_zero,show conjugation infinity=infinity from rfl,inversion_infty,plane_finite,map_zero]
  · change plane (inversion (conjugation (inversion (finite w))))=conj w
    rw [finite_inversion zero,show ∀z,conjugation (finite z)=finite (conj z) from fun _=>rfl,finite_inversion ((map_ne_zero _).mpr (inv_ne_zero zero))]
    rw [plane_finite,map_inv₀,inv_inv]

theorem SpinRiemannSphere.conjugation_real:ContMDiff Rp Rp ∞ conjugation:=by
  intro p
  cases p using OnePoint.rec with
  | coe z=>
    apply spin_real_smooth_via_charts _ plane plane plane_maximal plane_maximal
      ((plane_source _).mpr (OnePoint.coe_ne_infty _)) ((plane_source _).mpr (OnePoint.coe_ne_infty _)) conjugation.continuous.continuousAt
    exact Complex.conjCLE.contDiff.contDiffAt
  | infty=>
    apply spin_real_smooth_via_charts _ pole pole pole_maximal pole_maximal
      ((pole_source infinity).mpr (OnePoint.infty_ne_coe _)) ((pole_source infinity).mpr (OnePoint.infty_ne_coe _)) conjugation.continuous.continuousAt
    exact Complex.conjCLE.contDiff.contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall conjugation_pole)

def SpinRiemannSphere.conjDif:SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere where
  toEquiv:=conjugation.toEquiv
  contMDiff_toFun:=conjugation_real
  contMDiff_invFun:=conjugation_real

def SpinRiemannSphere.invDif:SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere where
  toEquiv:=inversion.toEquiv
  contMDiff_toFun:=fun p=>spinComplexChart_smoothReal (inversion_hol (x:=p))
  contMDiff_invFun:=fun p=>spinComplexChart_smoothReal (inversion_hol (x:=p))

def spinSignedCoordinate (a:Bool) (x:ℝ):ℝ:=if a then -x else x
def spinSignedPolar (a b:Bool) (p:R2):R2:=(spinSignedCoordinate a p.1,spinSignedCoordinate b p.2)

def spinPolarReflection:Bool→Bool→(SpinRiemannSphere≃ₘ^∞⟮Rp,Rp⟯SpinRiemannSphere)
  | false,false=>Diffeomorph.refl Rp SpinRiemannSphere ∞
  | true,false=>SpinRiemannSphere.conjDif
  | true,true=>SpinRiemannSphere.invDif
  | false,true=>SpinRiemannSphere.conjDif.trans SpinRiemannSphere.invDif

theorem spinPolarExp_conjugation (p:R2):spinLogPolarExp (spinSignedPolar true false p)=conj (spinLogPolarExp p):=by
  rw [spinLogPolarExp,spinLogPolarExp,←Complex.exp_conj]
  apply congrArg Complex.exp
  dsimp [spinLogPolarVector,spinSignedPolar,spinSignedCoordinate]
  push_cast
  simp [map_add,map_mul,map_ofNat]

theorem spinPolarExp_inverse (p:R2):spinLogPolarExp (spinSignedPolar true true p)=(spinLogPolarExp p)⁻¹:=by
  rw [spinLogPolarExp,spinLogPolarExp,←Complex.exp_neg]
  apply congrArg Complex.exp
  dsimp [spinLogPolarVector,spinSignedPolar,spinSignedCoordinate];push_cast;ring

theorem spinPolarReflection_projects (a b:Bool) (p:R2):
    spinPolarReflection a b (SpinRiemannSphere.finite (spinLogPolarExp p))=
      SpinRiemannSphere.finite (spinLogPolarExp (spinSignedPolar a b p)):=by
  have nz (q:R2):spinLogPolarExp q≠0:=Complex.exp_ne_zero _
  cases a <;> cases b
  · rfl
  · change SpinRiemannSphere.inversion (SpinRiemannSphere.finite (conj (spinLogPolarExp p)))=_
    rw [SpinRiemannSphere.finite_inversion ((map_ne_zero _).mpr (nz p))]
    rw [←spinPolarExp_conjugation,←spinPolarExp_inverse]
    apply congrArg (fun q=>SpinRiemannSphere.finite (spinLogPolarExp q));exact Prod.ext (neg_neg _) rfl
  · exact congrArg SpinRiemannSphere.finite (spinPolarExp_conjugation p).symm
  · exact (SpinRiemannSphere.finite_inversion (nz p)).trans (congrArg SpinRiemannSphere.finite (spinPolarExp_inverse p).symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinRiemannSphere.conjDif
#print axioms TwoAxisHelicoid.Paper.spinPolarReflection_projects
