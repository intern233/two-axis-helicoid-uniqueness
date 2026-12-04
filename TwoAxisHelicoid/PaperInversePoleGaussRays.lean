import TwoAxisHelicoid.MeromorphicHeightPowerCoordinate
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology

/-- In a holomorphic inverse pole chart, both signs of the exact levels
2πi N have sequences escaping to infinity along their prescribed rays.
The direction is recorded in the original physical height coordinate. -/
theorem pole_ray_realizes_unit_values (m : ℕ) (f k G : ℂ → ℂ)
    (af : AnalyticAt ℂ f 0) (ak : AnalyticAt ℂ k 0) (f0 : f 0 = 0) (k0 : k 0 = 0)
    (inverse : ∀ᶠ u in 𝓝 (0:ℂ), f (k u) = u)
    (power : ∀ᶠ z in 𝓝[≠] (0:ℂ), G z⁻¹ = ((f z)^m)⁻¹)
    (b : ℂ) (nb : b ≠ 0)
    (phase : (b^m)⁻¹ = 2*(Real.pi:ℂ)*I ∨ (b^m)⁻¹ = -(2*(Real.pi:ℂ)*I)) :
    deriv k 0 ≠ 0 ∧ ∃ (r : ℕ → ℝ) (w : ℕ → ℂ),
      Tendsto r atTop (𝓝 0) ∧ (∀ j, r j ≠ 0) ∧
      Tendsto (fun j => (r j:ℂ)*w j) atTop (𝓝 (b*deriv k 0)⁻¹) ∧
      ∀ᶠ j in atTop, exp (G (w j)) = 1 := by
  have da := ((k0 ▸ af.differentiableAt.hasDerivAt).comp 0 ak.differentiableAt.hasDerivAt)
  have dk : deriv k 0 ≠ 0 := by
    intro h
    have di : HasDerivAt (fun x : ℂ => x) (deriv f (k 0)*deriv k 0) 0 :=
      da.congr_of_eventuallyEq (inverse.mono fun _ e => e.symm)
    simpa [h] using di.unique (hasDerivAt_id (0:ℂ))
  let r := fun j : ℕ => 1/((j:ℝ)+1)
  let p := fun j : ℕ => (r j:ℂ)*b
  have small : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have rn (j : ℕ) : r j ≠ 0 := by dsimp [r]; positivity
  have pn (j : ℕ) : p j ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (rn j)) nb
  have zero : Tendsto p atTop (𝓝 0) := by
    simpa [p,Function.comp_def] using ((continuous_ofReal.continuousAt.tendsto.comp small).mul_const b)
  have punct : Tendsto p atTop (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨zero,Eventually.of_forall pn⟩
  have right := zero.eventually inverse
  have kn : ∀ᶠ j in atTop, k (p j) ≠ 0 := by
    filter_upwards [right] with j hj eq
    exact pn j ((hj.symm.trans (congrArg f eq)).trans f0)
  have kz : Tendsto (fun j => k (p j)) atTop (𝓝 (0:ℂ)) := by
    simpa [Function.comp_def,k0] using ak.continuousAt.tendsto.comp zero
  have punctK : Tendsto (fun j => k (p j)) atTop (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨kz,kn⟩
  have slopeLim : Tendsto (fun j => k (p j)/p j) atTop (𝓝 (deriv k 0)) := by
    simpa [Function.comp_def,slope_def_field,k0] using ak.differentiableAt.hasDerivAt.tendsto_slope.comp punct
  refine ⟨dk,r,fun j => (k (p j))⁻¹,small,rn,?_,?_⟩
  · have lim := (slopeLim.const_mul b).inv₀ (mul_ne_zero nb dk)
    apply lim.congr'
    filter_upwards [kn] with j hj
    field_simp [p,nb,hj,rn j]
    exact mul_comm _ _
  · filter_upwards [punctK.eventually power,right] with j h inv
    rw [h,inv]
    have scalar : ((r j:ℂ)^m)⁻¹ = (((j+1)^m:ℕ):ℂ) := by
      simp [r,inv_pow]
    rw [show p j=(r j:ℂ)*b from rfl,mul_pow,mul_inv_rev,scalar]
    rcases phase with plus|minus
    · rw [plus,mul_comm]
      exact exp_nat_mul_two_pi_mul_I _
    · rw [minus,neg_mul,mul_comm,exp_neg,exp_nat_mul_two_pi_mul_I,inv_one]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.pole_ray_realizes_unit_values
