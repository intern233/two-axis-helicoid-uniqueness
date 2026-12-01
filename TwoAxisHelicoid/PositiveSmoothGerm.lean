import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric
open scoped Topology ContDiff

/-- A smooth real function positive at a point has a globally positive
smooth representative of the same germ. This localizes the global
coefficient curvature formulas without assuming positivity elsewhere. -/
theorem positive_smooth_germ {j : ℂ → ℝ} (smooth : ContDiff ℝ ∞ j)
    {p : ℂ} (positive : 0<j p) :
    ∃ k : ℂ → ℝ, ContDiff ℝ ∞ k ∧ (∀ z,0<k z) ∧ k=ᶠ[𝓝 p] j := by
  obtain ⟨δ,hδ,inside⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const smooth.continuous).mem_nhds positive)
  let χ : ContDiffBump p := ⟨δ/2,δ,by positivity,by linarith⟩
  let k : ℂ → ℝ := fun z => χ z*j z+(1-χ z)
  refine ⟨k,(χ.contDiff.mul smooth).add (contDiff_const.sub χ.contDiff),?_,?_⟩
  · intro z
    by_cases zero : χ z=0
    · simp [k,zero]
    · have inBall : z∈ball p δ := by
        have support : z∈Function.support χ := zero
        simpa only [χ.support_eq] using support
      have posJ : 0<j z := inside inBall
      have posχ : 0<χ z := lt_of_le_of_ne χ.nonneg (Ne.symm zero)
      have rest : 0≤1-χ z := sub_nonneg.mpr χ.le_one
      exact add_pos_of_pos_of_nonneg (mul_pos posχ posJ) rest
  · filter_upwards [χ.eventuallyEq_one_of_mem_ball (by
      change dist p p<δ/2
      simp only [dist_self]
      positivity)] with z one
    change χ z*j z+(1-χ z)=j z
    change χ z=1 at one
    rw [one,one_mul,sub_self,add_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_smooth_germ
