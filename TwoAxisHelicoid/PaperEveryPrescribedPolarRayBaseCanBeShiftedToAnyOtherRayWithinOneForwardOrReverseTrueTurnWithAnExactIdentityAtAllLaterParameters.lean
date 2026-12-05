import TwoAxisHelicoid.PaperEveryOrthonormallyParametrizedUniformComplexCircleIsAnActualOrientedPolarGraphRayTraversalWithAStartInOneFixedCompactInterval
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology unitInterval
theorem every_two_real_polar_starting_rays_differ_by_less_than_one_full_turn_in_either_chosen_direction_with_the_same_identity_persisting_at_every_real_parameter (α β e:ℝ)(sign:e=1 ∨ e= -1):
    (∃k∈Ico (0:ℝ) 1,∀t:ℝ,orientationRay ((α+e*(k+t):ℝ):OrientationCircle)=orientationRay ((β+e*t:ℝ):OrientationCircle)) ∧
    ∀x:ℝ,orientationRay ((α+e*(x+1):ℝ):OrientationCircle)=orientationRay ((α+e*x:ℝ):OrientationCircle):=by
  let v:ℝ:=e*(β-α)
  let k:ℝ:=(AddCircle.equivIco (1:ℝ) 0 (v:OrientationCircle)).val
  have rep:(k:OrientationCircle)=(v:OrientationCircle):=(AddCircle.equivIco (1:ℝ) 0).left_inv _
  have r:k∈Ico (0:ℝ) 1:=by simpa only [zero_add] using (AddCircle.equivIco (1:ℝ) 0 (v:OrientationCircle)).property
  have one:((1:ℝ):OrientationCircle)=0:=AddCircle.coe_period _
  constructor
  · refine ⟨k,r,?_⟩
    intro t
    congr 1
    rcases sign with rfl|rfl
    · simp only [one_mul] at *
      change (α:OrientationCircle)+((k:OrientationCircle)+(t:OrientationCircle))=(β:OrientationCircle)+(t:OrientationCircle)
      rw [rep]
      change (α:OrientationCircle)+(((1*(β-α):ℝ):OrientationCircle)+(t:OrientationCircle))=_
      simp only [one_mul,AddCircle.coe_sub]
      abel
    · simp only [neg_one_mul]
      change (α:OrientationCircle)-((k:OrientationCircle)+(t:OrientationCircle))=(β:OrientationCircle)-(t:OrientationCircle)
      rw [rep]
      change (α:OrientationCircle)-(((-1*(β-α):ℝ):OrientationCircle)+(t:OrientationCircle))=_
      simp only [neg_one_mul,AddCircle.coe_neg,AddCircle.coe_sub]
      abel
  · intro x
    congr 1
    rcases sign with rfl|rfl
    · simp only [one_mul,AddCircle.coe_add,one,add_zero]
    · simp only [neg_one_mul,AddCircle.coe_add,AddCircle.coe_neg,one,add_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_two_real_polar_starting_rays_differ_by_less_than_one_full_turn_in_either_chosen_direction_with_the_same_identity_persisting_at_every_real_parameter
