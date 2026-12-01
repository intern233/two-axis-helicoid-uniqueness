import TwoAxisHelicoid.RadialCutoffLimits
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter MeasureTheory
open scoped Topology

/-- The radial energy of the actual regularized C1 cutoff. -/
def regularizedRadialEnergy (R ε : ℝ) (L L₂ : ℝ → ℝ) : ℝ :=
  ∫ r in (0:ℝ)..R,
    (radialCutoffGradientCoefficient R ε (r:ℂ)*r)^2*L r-
      2*(regularizedRadialCutoff R ε (r:ℂ))^2*L₂ r

/-- The exact radial stability integral is the limit of energies of
genuine C1 compact cutoffs. Domination is proved from their uniform
value and gradient bounds; the center is excluded only as a null set. -/
theorem regularizedRadialEnergy_tendsto
    {ε : ℕ → ℝ} (positiveε : ∀ n,0<ε n) (vanishes : Tendsto ε atTop (𝓝 0))
    {R : ℝ} (positiveR : 0<R) {L L₂ : ℝ → ℝ}
    (continuousL : Continuous L) (continuousL₂ : Continuous L₂) :
    Tendsto (fun n => regularizedRadialEnergy R (ε n) L L₂) atTop
      (𝓝 (∫ r in (0:ℝ)..R,(4/R^2)*(1-r/R)^2*L r-2*(1-r/R)^4*L₂ r)) := by
  unfold regularizedRadialEnergy
  simp_rw [intervalIntegral.integral_of_le positiveR.le]
  let bound := fun r : ℝ => (4/R^2)*|L r|+2*|L₂ r|
  have continuousBound : Continuous bound := by dsimp [bound]; fun_prop
  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply Filter.Eventually.of_forall
    intro n
    have slope := regularizedRadialCutoff_radial_slope_continuous R (positiveε n)
    have value := (regularizedRadialCutoff_c1 R (positiveε n)).continuous.comp
      Complex.continuous_ofReal
    exact (((slope.pow 2).mul continuousL).sub
      (((value.pow 2).const_mul 2).mul continuousL₂)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro n
    apply Filter.Eventually.of_forall
    intro r
    have slopeBound := regularizedRadialCutoff_radial_slope_bound
      (r := r) positiveR (positiveε n)
    have valueBound := regularizedRadialCutoff_value_bounds (ε := ε n) positiveR (r:ℂ)
    have slopeSquared : (radialCutoffGradientCoefficient R (ε n) (r:ℂ)*r)^2≤4/R^2 := by
      have square := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr slopeBound
      simpa only [sq_abs,div_pow,show (2:ℝ)^2=4 by norm_num] using square
    have valueSquared : (regularizedRadialCutoff R (ε n) (r:ℂ))^2≤1 := by
      nlinarith [valueBound.1,valueBound.2]
    calc
      ‖(radialCutoffGradientCoefficient R (ε n) (r:ℂ)*r)^2*L r-
          2*(regularizedRadialCutoff R (ε n) (r:ℂ))^2*L₂ r‖
          ≤ (radialCutoffGradientCoefficient R (ε n) (r:ℂ)*r)^2*|L r|+
            2*(regularizedRadialCutoff R (ε n) (r:ℂ))^2*|L₂ r| := by
        have estimate := norm_sub_le
          ((radialCutoffGradientCoefficient R (ε n) (r:ℂ)*r)^2*L r)
          (2*(regularizedRadialCutoff R (ε n) (r:ℂ))^2*L₂ r)
        rw [norm_mul,norm_mul,norm_mul] at estimate
        simpa only [norm_pow,Real.norm_eq_abs,sq_abs,
          abs_of_nonneg (by norm_num : (0:ℝ)≤2)] using estimate
      _ ≤ bound r := by
        dsimp [bound]
        have first := mul_le_mul_of_nonneg_right slopeSquared (abs_nonneg (L r))
        have second := mul_le_mul_of_nonneg_right valueSquared (abs_nonneg (L₂ r))
        nlinarith
  · exact (continuousBound.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have slope := regularizedRadialCutoff_radial_slope_tendsto vanishes positiveR hr.1 hr.2
    have value := regularizedRadialCutoff_radial_value_tendsto vanishes positiveR hr.1.le hr.2
    have result := ((slope.pow 2).mul (tendsto_const_nhds (x := L r))).sub
      (((value.pow 2).const_mul 2).mul (tendsto_const_nhds (x := L₂ r)))
    convert result using 1
    ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regularizedRadialEnergy_tendsto
