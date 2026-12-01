import TwoAxisHelicoid.OrientationCircleInvolution

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

theorem orientationCircle_degree_neg_one_lift_strictAnti
    {h : OrientationCircle → OrientationCircle} (injective : Injective h)
    {F : ℝ → ℝ} (continuous : Continuous F)
    (lift : ∀ t, (F t : OrientationCircle)=h (t : OrientationCircle))
    (period : ∀ t, F (t+1)=F t-1) : StrictAnti F := by
  have increasing := orientationCircle_degree_one_lift_strictMono
    (neg_injective.comp injective) continuous.neg
    (h := fun c => -h c) (F := fun t => -F t)
    (fun t => by rw [AddCircle.coe_neg,lift])
    (fun t => by rw [period]; ring)
  intro a b hab
  have h := increasing hab
  linarith

theorem decreasing_orientation_circle_lift_fixed_parameter
    (h : OrientationCircle → OrientationCircle) (injective : Injective h)
    (degree : HasOrientationCircleDegree h (-1))
    (t : ℝ) (fixed : h (t : OrientationCircle)=(t : OrientationCircle)) :
    ∃ r : ℝ → ℝ, Continuous r ∧ StrictAnti r ∧ r t=t ∧
      ∀ x, (r x : OrientationCircle)=h (x : OrientationCircle) := by
  obtain ⟨F,continuous,lift,period⟩ := degree
  have zero : ((F t-t : ℝ) : OrientationCircle)=0 := by
    rw [AddCircle.coe_sub,lift,fixed,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp zero
  have shift : (n : ℝ)=F t-t := by simpa using hn
  let r : ℝ → ℝ := fun x => F x-n
  have continuousR : Continuous r := continuous.sub continuous_const
  have liftR (x : ℝ) : (r x : OrientationCircle)=h (x : OrientationCircle) := by
    change ((F x-n : ℝ) : OrientationCircle)=_
    rw [AddCircle.coe_sub,orientationCircle_int_zero,sub_zero,lift]
  have periodR (x : ℝ) : r (x+1)=r x-1 := by
    dsimp only [r]
    rw [period]
    push_cast
    ring
  exact ⟨r,continuousR,orientationCircle_degree_neg_one_lift_strictAnti injective continuousR liftR periodR,
    by dsimp only [r]; linarith,liftR⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.decreasing_orientation_circle_lift_fixed_parameter
