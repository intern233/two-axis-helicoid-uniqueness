import TwoAxisHelicoid.PaperSpinBasedPolarInverses
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

structure SpinUnitCircleGerm where
  coord:PartialDiffeomorph Rp Rp ℂ ℂ ∞
  source:sphere (0:ℂ) 1⊆coord.source
  image:coord '' sphere 0 1=sphere 0 1

namespace SpinUnitCircleGerm
variable (E:SpinUnitCircleGerm)

theorem to_circle {x:ℂ} (hx:x∈sphere (0:ℂ) 1):E.coord x∈sphere (0:ℂ) 1:=E.image ▸ mem_image_of_mem E.coord hx
theorem target:sphere (0:ℂ) 1⊆E.coord.target:=by
  rintro y hy
  obtain ⟨x,hx,rfl⟩:=E.image ▸ hy
  exact E.coord.map_source (E.source hx)

theorem from_circle {y:ℂ} (hy:y∈sphere (0:ℂ) 1):E.coord.symm y∈sphere (0:ℂ) 1:=by
  obtain ⟨x,hx,rfl⟩:=E.image ▸ hy
  exact (E.coord.left_inv (E.source hx)).symm ▸ hx

def unitAction:Circle≃ₜCircle where
  toFun:=fun z=>⟨E.coord z,E.to_circle z.property⟩
  invFun:=fun z=>⟨E.coord.symm z,E.from_circle z.property⟩
  left_inv z:=Subtype.ext (E.coord.left_inv (E.source z.property))
  right_inv z:=Subtype.ext (E.coord.right_inv (E.target z.property))
  continuous_toFun:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (E.coord.toOpenPartialHomeomorph.continuousAt (E.source z.property)).comp continuous_subtype_val.continuousAt
  continuous_invFun:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (E.coord.symm.toOpenPartialHomeomorph.continuousAt (E.target z.property)).comp continuous_subtype_val.continuousAt

def circleAction:OrientationCircle≃ₜOrientationCircle:=orientationCircleHomeomorph.trans (E.unitAction.trans orientationCircleHomeomorph.symm)

theorem circleAction_action (x:OrientationCircle):orientationRay (E.circleAction x)=E.coord (orientationRay x):=by
  change (orientationCircleHomeomorph (orientationCircleHomeomorph.symm (E.unitAction (orientationCircleHomeomorph x))) : ℂ)=_
  rw [orientationCircleHomeomorph.apply_symm_apply];rfl

theorem physical_center_lift:∃(d:ℤ) (F:ℝ→ℝ),(d=1 ∨ d= -1) ∧ Continuous F ∧
    (∀x,spinLogPolarExp (F x,0)=E.coord (spinLogPolarExp (x,0))) ∧ (∀x,F (x+1)=F x+d):=by
  obtain ⟨d,dg,F,c,act,p⟩:=orientationCircle_homeomorphism_degree E.circleAction
  refine ⟨d,F,dg,c,fun x=>?_,p⟩
  rw [spinLogPolar_ray,spinLogPolar_ray,act,E.circleAction_action]

end SpinUnitCircleGerm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinUnitCircleGerm.physical_center_lift
