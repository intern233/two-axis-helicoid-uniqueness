import TwoAxisHelicoid.HarmonicCriticalCircleMoment
import TwoAxisHelicoid.CircleAverageStrictPositivity

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace Real
open scoped Topology

/-- Vanishing value and differential force vanishing of every affine
boundary moment. Only continuity, not harmonic continuation, is required
at the boundary circle. -/
theorem harmonic_critical_boundary_affine_moment {h : ℂ → ℝ} {R : ℝ}
    (positive : 0<R) (continuousH : ContinuousOn h (closedBall 0 R))
    (harmonic : HarmonicOnNhd h (ball 0 R))
    (zero : h 0=0) (critical : fderiv ℝ h 0=0)
    (L : ℂ →L[ℝ] ℝ) (c : ℝ) :
    circleAverage (fun z => h z*(L z-c)) 0 R=0 := by
  have continuousMoment : ContinuousOn (fun z => h z*(L z-c)) (closedBall 0 R) :=
    continuousH.mul (L.continuous.continuousOn.sub continuousOn_const)
  have continuousRadius : ContinuousOn
      (circleAverage (fun z => h z*(L z-c)) 0) (Ioc 0 R) := by
    apply ContinuousOn.circleAverage _ (fun r hr => hr.1.le)
    apply continuousMoment.mono
    intro z hz
    exact mem_closedBall_zero_iff.mpr (by simpa only [sub_zero] using hz.2)
  apply continuousRadius.eq_of_eqOn_Ioo positive
  intro r hr
  have sphereDomain : sphere (0:ℂ) |r|⊆closedBall 0 R := by
    rw [abs_of_pos hr.1]
    exact sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le)
  have cVector : CircleIntegrable (fun z => (h z) • z) 0 r :=
    ((continuousH.smul continuousOn_id).mono sphereDomain).circleIntegrable'
  have cLinear : CircleIntegrable (fun z => h z*L z) 0 r :=
    ((continuousH.mul L.continuous.continuousOn).mono sphereDomain).circleIntegrable'
  have cConstant : CircleIntegrable (fun z => c*h z) 0 r :=
    ((continuousOn_const.mul continuousH).mono sphereDomain).circleIntegrable'
  have meanH : circleAverage h 0 r=0 := by
    rw [(harmonic.mono (show closedBall (0:ℂ) |r|⊆ball 0 R by
      rw [abs_of_pos hr.1];exact closedBall_subset_ball hr.2)).circleAverage_eq,zero]
  have meanLinear : circleAverage (fun z => h z*L z) 0 r=0 := by
    have transport := L.circleAverage_comp_comm cVector
    rw [harmonic_critical_inner_circle_moment hr.1 hr.2 harmonic zero critical,map_zero]
      at transport
    simpa only [Function.comp_def,map_smul,smul_eq_mul] using transport
  have identity : (fun z => h z*(L z-c))=(fun z => h z*L z-c*h z) := by
    funext z
    ring
  rw [identity,circleAverage_fun_sub cLinear cConstant,meanLinear]
  have constantMean : circleAverage (fun z => c*h z) 0 r=c*circleAverage h 0 r := by
    simpa only [smul_eq_mul] using (circleAverage_fun_smul (a := c) (f := h) (c := 0) (R := r))
  rw [constantMean,meanH,mul_zero,sub_zero]

/-- A harmonic function whose boundary signs are separated by one chord
cannot have a zero critical point at the center. This is the analytic
obstruction used in convex-boundary projection arguments. The boundary
sign condition remains explicit here; it is not assumed of an arbitrary
Morrey disk or of an original candidate. -/
theorem harmonic_boundary_chord_prevents_zero_critical_point
    {h : ℂ → ℝ} {R : ℝ} (positive : 0<R)
    (continuousH : ContinuousOn h (closedBall 0 R))
    (harmonic : HarmonicOnNhd h (ball 0 R)) (zero : h 0=0)
    (L : ℂ →L[ℝ] ℝ) (c : ℝ)
    (sign : ∀ z∈sphere (0:ℂ) R,0≤h z*(L z-c))
    (strict : ∃ z∈sphere (0:ℂ) R,0<h z*(L z-c)) :
    fderiv ℝ h 0≠0 := by
  intro critical
  have moment := harmonic_critical_boundary_affine_moment positive continuousH
    harmonic zero critical L c
  have continuousMoment : ContinuousOn (fun z => h z*(L z-c)) (sphere 0 R) := (continuousH.mul
    (L.continuous.continuousOn.sub continuousOn_const)).mono sphere_subset_closedBall
  have positiveMoment := circle_average_pos_of_boundary_positive_somewhere
    (f := fun z => h z*(L z-c)) (c := 0) (r := R)
    (by simpa only [abs_of_pos positive] using continuousMoment)
    (by simpa only [abs_of_pos positive] using sign)
    (by simpa only [abs_of_pos positive] using strict)
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_boundary_chord_prevents_zero_critical_point
