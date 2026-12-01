import TwoAxisHelicoid.HorizontalNormalTilt

set_option autoImplicit false
namespace TwoAxisHelicoid.Paper
open Real Set Filter Topology Bornology
open scoped Topology

/-- A continuous even real function which is nonzero sufficiently far
out has the same constant sign at both ends of the real axis. -/
theorem continuous_even_nonzero_infinity_signed {f:ℝ → ℝ}
    (continuous:Continuous f) (even:∀ s,f (-s)=f s)
    (nonzero:∀ᶠ s in cobounded ℝ,f s≠0) :
    ∃ ε:ℝ,(ε=1 ∨ ε= -1) ∧ ∀ᶠ s in cobounded ℝ,0<ε*f s := by
  obtain ⟨B,_,bound⟩:=Filter.hasBasis_cobounded_norm.eventually_iff.mp nonzero
  let R:=max B 0
  have R0:0≤R:=le_max_right _ _
  have ne (s:ℝ) (hs:R<s):f s≠0 := by
    apply bound
    change B≤‖s‖
    rw [Real.norm_eq_abs,abs_of_pos (lt_of_le_of_lt R0 hs)]
    exact (le_max_left _ _).trans hs.le
  obtain ⟨ε,sign,positive⟩:=continuous_nonzero_ray_signed continuous.continuousOn ne
  refine ⟨ε,sign,?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with s hs
  have far : R < |s| := hs
  by_cases pos : 0 ≤ s
  · rw [abs_of_nonneg pos] at far
    exact positive s far
  · rw [abs_of_neg (lt_of_not_ge pos)] at far
    have h:=positive (-s) far
    rwa [even] at h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_even_nonzero_infinity_signed
