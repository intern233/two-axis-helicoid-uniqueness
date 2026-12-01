import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
namespace TwoAxisHelicoid
open Filter
open scoped Topology ContDiff

def squaredPositivePart (x : ℝ) : ℝ := (max x 0)^2

theorem squaredPositivePart_hasDerivAt (x : ℝ) :
    HasDerivAt squaredPositivePart (2*max x 0) x := by
  rcases lt_trichotomy x 0 with negative | zero | positive
  · have same : squaredPositivePart=ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
      filter_upwards [eventually_lt_nhds negative] with y hy
      simp only [squaredPositivePart,max_eq_right hy.le,zero_pow (by decide : 2≠0)]
    simpa only [max_eq_right negative.le,mul_zero] using
      (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq same
  · subst x
    have slopeEq : slope squaredPositivePart 0=(fun x : ℝ => max x 0) := by
      funext y
      by_cases h : 0≤y
      · rcases eq_or_ne y 0 with rfl | nonzero
        · simp [slope,squaredPositivePart]
        · simp only [slope,squaredPositivePart,max_self,zero_pow (by decide : 2≠0),
            max_eq_left h,vsub_eq_sub,sub_zero,smul_eq_mul]
          field_simp
      · simp [slope,squaredPositivePart,max_eq_right (le_of_not_ge h)]
    rw [hasDerivAt_iff_tendsto_slope,slopeEq]
    have continuousMax : Continuous (fun x : ℝ => max x 0) :=
      continuous_id.max continuous_const
    simpa only [max_self,mul_zero] using
      (continuousMax.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · have same : squaredPositivePart=ᶠ[𝓝 x] (fun y : ℝ => y^2) := by
      filter_upwards [eventually_gt_nhds positive] with y hy
      simp only [squaredPositivePart,max_eq_left hy.le]
    simpa [max_eq_left positive.le] using
      ((hasDerivAt_id x).pow 2).congr_of_eventuallyEq same

/-- Squaring the positive part yields a genuine C1 profile across its
cutoff point; the boundary derivative is proved, not assumed. -/
theorem squaredPositivePart_c1 : ContDiff ℝ 1 squaredPositivePart := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (squaredPositivePart_hasDerivAt x).differentiableAt,?_⟩
  have derivative : deriv squaredPositivePart=(fun x : ℝ => 2*max x 0) :=
    funext fun x => (squaredPositivePart_hasDerivAt x).deriv
  rw [derivative]
  exact (continuous_id.max continuous_const).const_mul 2

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.squaredPositivePart_c1
