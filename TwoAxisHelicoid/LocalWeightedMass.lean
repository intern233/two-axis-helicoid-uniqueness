import TwoAxisHelicoid.SmoothRadialBump
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric MeasureTheory
open scoped Topology

/-- Multiplication by a smooth compact cutoff only needs continuity
of the density near the actual closed support. -/
theorem local_weighted_cutoff_integrable {W ψ : ℂ → ℝ}
    (continuousψ : Continuous ψ) (compactψ : HasCompactSupport ψ)
    (continuousW : ∀ z∈tsupport ψ,ContinuousAt W z) :
    Integrable (fun z => W z*(ψ z)^2) := by
  have continuous : Continuous (fun z => W z*(ψ z)^2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases member : z∈tsupport ψ
    · exact (continuousW z member).mul (continuousψ.continuousAt.pow 2)
    · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp member] with w hw
      simp only [hw,Pi.zero_apply,zero_pow (by decide : 2≠0),mul_zero]
  have compact : HasCompactSupport (fun z => W z*(ψ z)^2) := by
    apply HasCompactSupport.of_support_subset_isCompact compactψ
    intro z hz
    apply subset_closure
    intro zero
    apply hz
    simp only [zero,zero_pow (by decide : 2≠0),mul_zero]
  exact continuous.integrable_of_hasCompactSupport compact

/-- A nonnegative local density on a central disk is bounded by its
compactly weighted mass. No global density regularity is needed. -/
theorem central_mass_le_weighted {W : ℂ → ℝ} {R : ℝ} (positiveR : 0<R)
    (continuousW : ContinuousOn W (ball (0:ℂ) (3*R)))
    (nonnegative : ∀ z∈ball (0:ℂ) (3*R),0≤W z)
    {A : Set ℂ} (measurableA : MeasurableSet A) (inside : A ⊆ closedBall (0:ℂ) R) :
    (∫ z in A,W z)≤∫ z : ℂ,W z*(smoothRadialBump R z)^2 := by
  have integrable : Integrable (fun z : ℂ => W z*(smoothRadialBump R z)^2) :=
    local_weighted_cutoff_integrable (smoothRadialBump_smooth R).continuous
      (smoothRadialBump_compact positiveR) (fun z hz => continuousW.continuousAt
        (isOpen_ball.mem_nhds ((closedBall_subset_ball (by linarith : 2*R<3*R))
          (smoothRadialBump_support positiveR hz))))
  have nonnegativeWeighted (z : ℂ) : 0≤W z*(smoothRadialBump R z)^2 := by
    by_cases zero : smoothRadialBump R z=0
    · simp only [zero,zero_pow (by decide : 2≠0),mul_zero,le_refl]
    · exact mul_nonneg (nonnegative z ((closedBall_subset_ball (by linarith : 2*R<3*R))
        (smoothRadialBump_support positiveR (subset_closure zero)))) (sq_nonneg _)
  have same : (∫ z in A,W z)=∫ z in A,W z*(smoothRadialBump R z)^2 := by
    apply setIntegral_congr_fun measurableA
    intro z hz
    dsimp only
    rw [smoothRadialBump_one positiveR (mem_closedBall_zero_iff.mp (inside hz)),one_pow,mul_one]
  rw [same]
  exact setIntegral_le_integral integrable (Filter.Eventually.of_forall nonnegativeWeighted)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.central_mass_le_weighted
