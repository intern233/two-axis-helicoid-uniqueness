import TwoAxisHelicoid.LocalDiffeomorphFiberSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

def regularizedSqrt (δ a : ℝ) : ℝ := Real.sqrt (a+δ^2)-δ

theorem regularizedSqrt_zero {δ : ℝ} (positiveδ : 0≤δ) : regularizedSqrt δ 0=0 := by
  simp only [regularizedSqrt,zero_add,Real.sqrt_sq positiveδ,sub_self]

theorem regularizedSqrt_bounds {a δ : ℝ} (nonnegative : 0≤a) (positiveδ : 0≤δ) :
    0≤regularizedSqrt δ a ∧ (regularizedSqrt δ a)^2≤a := by
  have inside : 0≤a+δ^2 := by positivity
  have square := Real.sq_sqrt inside
  have root := Real.sqrt_nonneg (a+δ^2)
  have lower : δ≤Real.sqrt (a+δ^2) := by nlinarith
  constructor
  · exact sub_nonneg.mpr lower
  · dsimp only [regularizedSqrt]
    nlinarith [mul_nonneg positiveδ (sub_nonneg.mpr lower)]

theorem regularizedSqrt_square_limit {a : ℝ} (nonnegative : 0≤a) :
    Tendsto (fun δ : ℝ => (regularizedSqrt δ a)^2) (𝓝 0) (𝓝 a) := by
  have continuous : Continuous (fun δ : ℝ => (Real.sqrt (a+δ^2)-δ)^2) := by fun_prop
  simpa only [regularizedSqrt,zero_pow (by decide : 2≠0),add_zero,sub_zero,
    Real.sq_sqrt nonnegative] using continuous.tendsto 0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Positive regularization gives an actual smooth compact test from
a nonnegative smooth compact function. Its support is preserved. -/
theorem regularizedSqrt_smooth {S : M → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ S) (nonnegative : ∀ x,0≤S x)
    {δ : ℝ} (positiveδ : 0<δ) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun x => regularizedSqrt δ (S x)) := by
  intro x
  have positive : 0<S x+δ^2 := by nlinarith [nonnegative x,sq_pos_of_pos positiveδ]
  exact ((Real.contDiffAt_sqrt positive.ne').contMDiffAt.comp x
    ((smooth x).add contMDiffAt_const)).sub contMDiffAt_const

omit [ChartedSpace ℂ M] in
theorem regularizedSqrt_compact {S : M → ℝ} (compact : HasCompactSupport S)
    {δ : ℝ} (positiveδ : 0≤δ) : HasCompactSupport (fun x => regularizedSqrt δ (S x)) :=
  compact.comp_left (regularizedSqrt_zero positiveδ)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regularizedSqrt_smooth
