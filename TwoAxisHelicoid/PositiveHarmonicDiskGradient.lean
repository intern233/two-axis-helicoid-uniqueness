import Mathlib.Analysis.Complex.BorelCaratheodory
import TwoAxisHelicoid.HarmonicLocalMaximum

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology

/-- A quantitative first derivative bound for a holomorphic function
with nonnegative real part. It follows directly from the proved
Borel--Caratheodory and Schwarz inequalities. -/
theorem positive_real_part_disk_derivative {f : ℂ → ℂ} {R : ℝ} (Rp : 0<R)
    (analytic : AnalyticOnNhd ℂ f (ball 0 R))
    (positive : 0<(f 0).re) (nonnegative : ∀ z∈ball 0 R, 0≤(f z).re) :
    ‖deriv f 0‖≤4*(f 0).re/R := by
  let q := fun z => f 0-f z
  have dq : DifferentiableOn ℂ q (ball 0 R) := analytic.differentiableOn.const_sub _
  have qzero : q 0=0 := sub_self _
  have upper (z : ℂ) (hz : z∈ball 0 R) : (q z).re≤(f 0).re := by
    simp only [q, sub_re]
    linarith [nonnegative z hz]
  have bounded (z : ℂ) (hz : z∈ball 0 (R/2)) : ‖q z‖≤2*(f 0).re := by
    have small := mem_ball_zero_iff.mp hz
    have full : z∈ball 0 R := mem_ball_zero_iff.mpr (by linarith)
    have b := borelCaratheodory_zero positive dq (fun z hz => upper z hz) Rp full qzero
    apply b.trans
    apply (div_le_iff₀ (by linarith : 0<R-‖z‖)).mpr
    nlinarith
  have estimate := norm_deriv_le_div_of_mapsTo_ball
    (dq.mono (ball_subset_ball (by linarith : R/2≤R)))
    (fun z hz => show q z∈closedBall (q 0) (2*(f 0).re) from by
      simpa only [qzero, mem_closedBall_zero_iff] using bounded z hz)
    (by positivity : 0<R/2)
  change ‖deriv (fun z => f 0-f z) 0‖≤_ at estimate
  rw [deriv_const_sub, norm_neg] at estimate
  convert estimate using 1; ring

/-- The gradient of a positive harmonic height on a conformal disk is
controlled by its actual height at the center. No Harnack or elliptic
regularity theorem is introduced as a parameter. -/
theorem positive_harmonic_disk_gradient {h : ℂ → ℝ} {R : ℝ} (Rp : 0<R)
    (harmonic : HarmonicOnNhd h (ball 0 R))
    (positive : 0<h 0) (nonnegative : ∀ z∈ball 0 R, 0≤h z) (v : ℂ) :
    ‖fderiv ℝ h 0 v‖≤(4*h 0/R)*‖v‖ := by
  obtain ⟨F, analytic, realpart⟩ := harmonic.exists_analyticOnNhd_ball_re_eq
  have zero := mem_ball_self Rp (x:=(0:ℂ))
  have bound := positive_real_part_disk_derivative Rp analytic
    (by simpa only [realpart zero] using positive)
    (fun z hz => by simpa only [realpart hz] using nonnegative z hz)
  have equal : h =ᶠ[𝓝 0] reCLM ∘ F := by
    filter_upwards [ball_mem_nhds (0:ℂ) Rp] with z hz
    exact (realpart hz).symm
  have derivative := (reCLM.hasFDerivAt.comp 0
    (((analytic 0 zero).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ)).congr_of_eventuallyEq equal
  rw [derivative.fderiv]
  change ‖(v*deriv F 0).re‖≤_
  calc
    ‖(v*deriv F 0).re‖ ≤ ‖v*deriv F 0‖ := by
      simpa only [Real.norm_eq_abs] using abs_re_le_norm (v*deriv F 0)
    _ = ‖deriv F 0‖*‖v‖ := by rw [norm_mul, mul_comm]
    _ ≤ (4*h 0/R)*‖v‖ := mul_le_mul_of_nonneg_right (by simpa only [realpart zero] using bound) (norm_nonneg v)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_real_part_disk_derivative
#print axioms TwoAxisHelicoid.positive_harmonic_disk_gradient
