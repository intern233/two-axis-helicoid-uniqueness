import TwoAxisHelicoid.PaperSpinAnnulusAngularInterpolation
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
local notation "R2" => ℝ × ℝ
local notation "I2" => 𝓘(ℝ,R2)

theorem spin_plane_smooth_inverse (f:R2→R2) (sf:ContDiff ℝ ∞ f) (bij:Bijective f)
    (inj:∀ x,Injective (fderiv ℝ f x)) : ContDiff ℝ ∞ (Equiv.ofBijective f bij).symm := by
  let H:=Equiv.ofBijective f bij
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let x:=H.symm y
  have hx:f x=y:=H.apply_symm_apply y
  let L:=fderiv ℝ f x
  have bj:Bijective L:=⟨inj x,(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp (inj x)⟩
  let D: R2 ≃L[ℝ] R2 := (LinearEquiv.ofBijective L.toLinearMap bj).toContinuousLinearEquiv
  have df:HasFDerivAt f (D : R2→L[ℝ]R2) x:=(sf.differentiable (by simp) x).hasFDerivAt
  have cf:ContDiffAt ℝ ∞ f x:=sf.contDiffAt
  let d:=cf.toOpenPartialHomeomorph f df (by simp)
  have op:f x∈d.target:=cf.image_mem_toOpenPartialHomeomorph_target df (by simp)
  rw [←hx]
  apply (cf.to_localInverse df (by simp)).congr_of_eventuallyEq
  filter_upwards [d.open_target.mem_nhds op] with v hv
  apply bij.1
  exact (H.apply_symm_apply v).trans (d.right_inv hv).symm

namespace SpinPositiveCircleCoordinate
variable (F:SpinPositiveCircleCoordinate)
def cylinderLift (p:R2):R2:=(F.blendAngle p.2 p.1,p.2)

theorem cylinderLift_smooth : ContDiff ℝ ∞ F.cylinderLift:=F.joint_smooth.prodMk contDiff_snd

theorem cylinderLift_bijective : Bijective F.cylinderLift := by
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ eq
    have ab:a=b:=congrArg Prod.snd eq
    subst b
    exact Prod.ext ((F.blend a).bijective_angle.1 (congrArg Prod.fst eq)) rfl
  · rintro ⟨y,b⟩
    obtain ⟨x,e⟩:=(F.blend b).bijective_angle.2 y
    exact ⟨(x,b),Prod.ext e rfl⟩

theorem cylinderLift_derivative_injective (p:R2):Injective (fderiv ℝ F.cylinderLift p) := by
  let L:=fderiv ℝ F.cylinderLift p
  have hd:HasFDerivAt F.cylinderLift L p:=(F.cylinderLift_smooth.differentiable (by simp) p).hasFDerivAt
  have snd:∀w:R2,(L w).2=w.2:=by
    intro w
    have q:HasFDerivAt (fun z:R2=>z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p:=hasFDerivAt_snd
    have q':HasFDerivAt (Prod.snd ∘ F.cylinderLift) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L) p:=
      (hasFDerivAt_snd (p:=F.cylinderLift p)).comp p hd
    change HasFDerivAt (fun z:R2=>z.2) _ p at q'
    exact congrArg (fun (T:R2→L[ℝ]ℝ)=>T w) (q'.unique q)
  let line:=fun t:ℝ=>(t,p.2)
  have diff:HasDerivAt line ((1:ℝ),(0:ℝ)) p.1 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have derivLine:HasDerivAt (F.cylinderLift ∘ line) (L (1,0)) p.1 := hd.comp_hasDerivAt p.1 diff
  let G:=F.blend p.2
  have hangle:HasDerivAt (F.cylinderLift ∘ line) (deriv G.angle p.1,0) p.1 :=
    ((G.smooth.differentiable (by simp) p.1).hasDerivAt).prodMk (hasDerivAt_const _ _)
  have fst:(L (1,0)).1=deriv G.angle p.1:=congrArg Prod.fst (derivLine.unique hangle)
  apply (injective_iff_map_eq_zero L).mpr
  rintro ⟨v,w⟩ eq
  have wz:w=0:=(snd (v,w)).symm.trans (congrArg Prod.snd eq)
  subst w
  have dec:(v,(0:ℝ))=v • ((1:ℝ),(0:ℝ)):=by simp
  change L (v,0)=0 at eq
  rw [dec,map_smul] at eq
  have z:=congrArg Prod.fst eq
  change v*(L (1,0)).1=0 at z
  rw [fst] at z
  have vz:= (mul_eq_zero.mp z).resolve_right (G.increasing _).ne'
  simp [vz]

def liftedAnnulus : R2 ≃ₘ^∞⟮I2,I2⟯ R2 where
  toEquiv:=Equiv.ofBijective _ F.cylinderLift_bijective
  contMDiff_toFun:=F.cylinderLift_smooth.contMDiff
  contMDiff_invFun:=(spin_plane_smooth_inverse _ F.cylinderLift_smooth F.cylinderLift_bijective F.cylinderLift_derivative_injective).contMDiff

end SpinPositiveCircleCoordinate
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPositiveCircleCoordinate.liftedAnnulus
