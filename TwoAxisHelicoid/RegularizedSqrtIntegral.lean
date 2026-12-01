import TwoAxisHelicoid.RegularizedSqrtTest
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory
open scoped Topology

/-- Regularized square-root tests recover the exact potential integral.
Continuity and compact support supply the integrable dominating
function, so no integrability or interchange-of-limit premise is added. -/
theorem regularizedSqrt_integral_limit {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {S V : X → ℝ}
    (continuousS : Continuous S) (compactS : HasCompactSupport S)
    (nonnegative : ∀ x,0≤S x) (continuousV : Continuous V) :
    Tendsto (fun n : ℕ => ∫ x,V x*(regularizedSqrt (1/((n:ℝ)+1)) (S x))^2 ∂μ)
      atTop (𝓝 (∫ x,V x*S x ∂μ)) := by
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have positive (n : ℕ) : 0≤δ n := by dsimp [δ]; positivity
  have continuous (n : ℕ) : Continuous (fun x => V x*(regularizedSqrt (δ n) (S x))^2) := by
    unfold regularizedSqrt
    fun_prop
  have bounded (n : ℕ) (x : X) : ‖V x*(regularizedSqrt (δ n) (S x))^2‖≤|V x| * S x := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (regularizedSqrt (δ n) (S x)))]
    exact mul_le_mul_of_nonneg_left (regularizedSqrt_bounds (nonnegative x) (positive n)).2 (abs_nonneg _)
  apply tendsto_integral_of_dominated_convergence (fun x => |V x| * S x)
  · intro n
    exact (continuous n).aestronglyMeasurable
  · exact (continuousV.abs.mul continuousS).integrable_of_hasCompactSupport compactS.mul_left
  · intro n
    exact Eventually.of_forall (bounded n)
  · apply Eventually.of_forall
    intro x
    exact tendsto_const_nhds.mul
      ((regularizedSqrt_square_limit (nonnegative x)).comp tendsto_one_div_add_atTop_nhds_zero_nat)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regularizedSqrt_integral_limit
