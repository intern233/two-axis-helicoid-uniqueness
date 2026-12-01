import TwoAxisHelicoid.PositiveHarmonicDiskGradient
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology

/-- An explicit second derivative estimate using positive real part.
This is obtained from Borel--Caratheodory followed by two first derivative
estimates; no boundary regularity or quantitative elliptic theorem is an input. -/
theorem positive_real_part_second_derivative {f : ℂ → ℂ} {R : ℝ}
    (Rp : 0<R) (analytic : AnalyticOnNhd ℂ f (ball 0 R))
    (positive : ∀ z∈ball 0 R, 0<(f z).re) :
    ‖deriv (deriv f) 0‖≤96*(f 0).re/R^2 := by
  have zero : (0:ℂ)∈ball 0 R := mem_ball_self Rp
  have zeroHalf : (0:ℂ)∈ball 0 (R/2) := mem_ball_self (by positivity)
  let q := fun z => f 0-f z
  have dq : DifferentiableOn ℂ q (ball 0 R) := analytic.differentiableOn.const_sub _
  have qzero : q 0=0 := sub_self _
  have bound (z : ℂ) (hz : z∈ball 0 (R/2)) : ‖q z‖≤2*(f 0).re := by
    have small := mem_ball_zero_iff.mp hz
    have full : z∈ball 0 R := mem_ball_zero_iff.mpr (by linarith)
    have h := borelCaratheodory_zero (positive 0 zero) dq (fun w hw => by
      change (f 0).re-(f w).re≤(f 0).re
      linarith [positive w hw]) Rp full qzero
    apply h.trans
    apply (div_le_iff₀ (by linarith : 0<R-‖z‖)).mpr
    nlinarith [positive 0 zero]
  have height (z : ℂ) (hz : z∈ball 0 (R/2)) : (f z).re≤3*(f 0).re := by
    have h := (abs_re_le_norm (q z)).trans (bound z hz)
    have lower := neg_abs_le (q z).re
    change -|(f 0).re-(f z).re|≤(f 0).re-(f z).re at lower
    change |(f 0).re-(f z).re|≤2*(f 0).re at h
    linarith
  have first (z : ℂ) (hz : z∈ball 0 (R/2)) : ‖deriv f z‖≤24*(f 0).re/R := by
    have inside (w : ℂ) (hw : w∈ball 0 (R/2)) : z+w∈ball 0 R := by
      apply mem_ball_zero_iff.mpr
      exact (norm_add_le _ _).trans_lt (by linarith [mem_ball_zero_iff.mp hz,mem_ball_zero_iff.mp hw])
    have shift : AnalyticOnNhd ℂ (fun w => f (z+w)) (ball 0 (R/2)) := fun w hw =>
      (analytic _ (inside w hw)).comp (analyticAt_const.add analyticAt_id)
    have estimate := positive_real_part_disk_derivative (by positivity : 0<R/2)
      shift (by simpa only [add_zero] using positive z (ball_subset_ball (by linarith : R/2≤R) hz))
      (fun w hw => (positive _ (inside w hw)).le)
    rw [deriv_comp_const_add,add_zero] at estimate
    have H := height z hz
    calc
      ‖deriv f z‖≤4*(f z).re/(R/2) := estimate
      _ ≤ 4*(3*(f 0).re)/(R/2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 24*(f 0).re/R := by ring
  have estimate := norm_deriv_le_div_of_mapsTo_ball
    (analytic.deriv.differentiableOn.mono (ball_subset_ball (by linarith : R/2≤R)))
    (fun z hz => show deriv f z∈closedBall (deriv f 0) (48*(f 0).re/R) from by
      apply mem_closedBall.mpr
      rw [dist_eq_norm]
      calc
        ‖deriv f z-deriv f 0‖≤‖deriv f z‖+‖deriv f 0‖ := norm_sub_le _ _
        _ ≤ 24*(f 0).re/R+24*(f 0).re/R := add_le_add (first z hz) (first 0 zeroHalf)
        _ = 48*(f 0).re/R := by ring)
    (by positivity : 0<R/2)
  convert estimate using 1; field_simp; ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_real_part_second_derivative
