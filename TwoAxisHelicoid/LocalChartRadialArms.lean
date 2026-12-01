import TwoAxisHelicoid.ComplexRadialArms
import TwoAxisHelicoid.Vendor.Schoenflies.Curve
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

namespace TwoAxisHelicoid
open Complex Set Metric Topology
open scoped Topology

theorem complexRadialArm_subset_closedBall (x : ℂ) (θ R : ℝ) :
    complexRadialArm x θ R⊆closedBall x R := by
  rintro q ⟨r,hr,rfl⟩
  rw [Metric.mem_closedBall,complexRadialPoint_distance,abs_of_nonneg hr.1]
  exact hr.2

/-- A straight radial interval in a genuine local coordinate chart
is an actual embedded arc on the target plane. -/
theorem chart_radial_arm_isArcBetween
    (e : OpenPartialHomeomorph ℂ Schoenflies.Plane) {x : ℂ} {R : ℝ} (θ : ℝ)
    (positive : 0<R) (source : closedBall x R⊆e.source) :
    Schoenflies.IsArcBetween (e '' complexRadialArm x θ R)
      (e x) (e (complexRadialPoint x R θ)) := by
  let line := fun t : ℝ => complexRadialPoint x (R*t) θ
  have continuousLine : Continuous line :=
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  have contained (t : ℝ) (ht : t∈Icc 0 1) : line t∈e.source := by
    apply source
    rw [Metric.mem_closedBall,complexRadialPoint_distance,
      abs_of_nonneg (mul_nonneg positive.le ht.1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 positive.le
  refine ⟨e ∘ line,e.continuousOn.comp continuousLine.continuousOn contained,?_,?_,?_,?_⟩
  · intro s hs t ht equal
    have same := e.injOn (contained s hs) (contained t ht) equal
    have radii := congrArg (fun q => dist q x) same
    change dist (complexRadialPoint x (R*s) θ) x=
      dist (complexRadialPoint x (R*t) θ) x at radii
    rw [complexRadialPoint_distance,complexRadialPoint_distance,
      abs_of_nonneg (mul_nonneg positive.le hs.1),
      abs_of_nonneg (mul_nonneg positive.le ht.1)] at radii
    exact mul_left_cancel₀ positive.ne' radii
  · ext q
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨line t,⟨R*t,⟨mul_nonneg positive.le ht.1,by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 positive.le⟩,rfl⟩,rfl⟩
    · rintro ⟨p,⟨r,hr,rfl⟩,rfl⟩
      refine ⟨r/R,⟨div_nonneg hr.1 positive.le,(div_le_one positive).mpr hr.2⟩,?_⟩
      change e (complexRadialPoint x (R*(r/R)) θ)=e (complexRadialPoint x r θ)
      rw [mul_div_cancel₀ r positive.ne']
  · simp only [Function.comp_apply,line,mul_zero,complexRadialPoint_zero]
  · simp only [Function.comp_apply,line,mul_one]

/-- Local coordinate changes preserve the exact one-point
intersection of two distinct radial arms. -/
theorem chart_radial_arms_meet_at_center
    (e : OpenPartialHomeomorph ℂ Schoenflies.Plane) {x : ℂ} {R α β : ℝ}
    (source : closedBall x R⊆e.source) (ordered : α<β) (width : β<α+2*Real.pi)
    {q : Schoenflies.Plane} (first : q∈e '' complexRadialArm x α R)
    (second : q∈e '' complexRadialArm x β R) : q=e x := by
  obtain ⟨u,hu,eu⟩ := first
  obtain ⟨v,hv,ev⟩ := second
  have equal : u=v := e.injOn
    (source (complexRadialArm_subset_closedBall x α R hu))
    (source (complexRadialArm_subset_closedBall x β R hv)) (eu.trans ev.symm)
  have center := complex_radial_arms_intersect_at_center ordered width hu (equal.symm ▸ hv)
  exact eu.symm.trans (congrArg e center)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.chart_radial_arm_isArcBetween
