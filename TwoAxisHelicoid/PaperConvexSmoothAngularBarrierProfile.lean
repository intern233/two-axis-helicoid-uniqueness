import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set MeasureTheory
open scoped ContDiff Interval
/-- Smooth convex activation for cutting off a strict local maximum. -/
def angularBarrierProfile (t:ℝ):ℝ:=∫s in 0..t,Real.smoothTransition s
theorem angularBarrierProfile_derivative (t:ℝ):HasDerivAt angularBarrierProfile (Real.smoothTransition t) t:=
  intervalIntegral.integral_hasDerivAt_right (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter) Real.smoothTransition.continuous.continuousAt
theorem angularBarrierProfile_smooth:ContDiff ℝ ∞ angularBarrierProfile:=by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t=>(angularBarrierProfile_derivative t).differentiableAt,?_⟩
  have e:deriv angularBarrierProfile=Real.smoothTransition:=funext fun t=>(angularBarrierProfile_derivative t).deriv
  rw [e]
  exact Real.smoothTransition.contDiff
theorem angularBarrierProfile_zero {t:ℝ} (ht:t≤0):angularBarrierProfile t=0:=by
  have eq:(∫s in 0..t,Real.smoothTransition s)=(∫_s in 0..t,(0:ℝ)):=by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_ge ht] at hs
    exact Real.smoothTransition.zero_of_nonpos hs.2
  simpa [angularBarrierProfile] using eq
theorem angularBarrierProfile_differential_sign (t:ℝ):
    0≤deriv angularBarrierProfile t ∧ 0≤deriv (deriv angularBarrierProfile) t ∧
      (0<t→0<deriv angularBarrierProfile t):=by
  have e:deriv angularBarrierProfile=Real.smoothTransition:=funext fun u=>(angularBarrierProfile_derivative u).deriv
  rw [e]
  exact ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.monotone.deriv_nonneg,Real.smoothTransition.pos_of_pos⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.angularBarrierProfile_differential_sign
#print axioms TwoAxisHelicoid.Paper.angularBarrierProfile_smooth
#print axioms TwoAxisHelicoid.Paper.angularBarrierProfile_zero
