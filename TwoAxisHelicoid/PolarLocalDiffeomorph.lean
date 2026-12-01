import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TwoAxisHelicoid.PolarMetricPullback
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.InverseFunction

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Function Manifold
open scoped ContDiff Manifold

theorem polarCartesian_derivative_injective {z : ℂ} (radius : z.re≠0) :
    Injective (fderiv ℝ polarCartesian z) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  change v=0
  have zero : fderiv ℝ polarCartesian z v=0 := hv
  have radial : v.re=0 := by
    have h := congrArg (fun w => inner ℝ (polarUnitDirection z.im) w) zero
    simp only [inner_zero_right] at h
    rw [polarCartesian_derivative,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right] at h
    simpa only [polarTransverse,polar_unit_transverse_inner,real_inner_self_eq_norm_sq,
      polarUnitDirection_norm,one_pow,mul_one,mul_zero,zero_add] using h
  rw [polarCartesian_derivative,radial,zero_smul,add_zero] at zero
  have imaginary : v.im=0 :=
    (smul_eq_zero.mp ((smul_eq_zero.mp zero).resolve_left radius)).resolve_right
      (polarTransverse_nonzero z)
  apply Complex.ext <;> assumption

/-- Actual polar coordinates are locally smoothly invertible away from
the radius-zero axis. -/
theorem polarCartesian_local_diffeomorph {z : ℂ} (radius : z.re≠0) :
    IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ polarCartesian z := by
  let D : ℂ →L[ℝ] ℂ := fderiv ℝ polarCartesian z
  let A : ℂ ≃L[ℝ] ℂ :=
    (D.toLinearMap.linearEquivOfInjective (polarCartesian_derivative_injective radius) rfl).toContinuousLinearEquiv
  apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_hasMFDerivAt_equiv
    polarCartesian polarCartesian_smooth.contMDiff z A
  have derivative := (polarCartesian_smooth.contMDiff.mdifferentiable (by simp) z).hasMFDerivAt
  rw [mfderiv_eq_fderiv] at derivative
  exact derivative

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.polarCartesian_local_diffeomorph
