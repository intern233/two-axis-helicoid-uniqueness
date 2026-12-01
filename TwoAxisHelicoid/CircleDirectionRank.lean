import TwoAxisHelicoid.CircleChordSigns
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Real Function Set Metric
open scoped ComplexConjugate

theorem circle_direction_linear_apply (φ : ℝ) (z : ℂ) :
    circleChordLinear φ φ z=Real.cos φ*z.re+Real.sin φ*z.im := by
  simp only [circleChordLinear,_root_.add_apply,_root_.smul_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
  rw [show (φ+φ)/2=φ by ring]

theorem circle_direction_linear_eq_inner (φ : ℝ) (z : ℂ) :
    circleChordLinear φ φ z=inner ℝ (circleMap 0 1 φ) z := by
  rw [circle_direction_linear_apply,Complex.inner]
  simp [circleMap,Complex.exp_re,Complex.exp_im,mul_re,mul_comm]

theorem circle_direction_linear_bound (φ : ℝ) (z : ℂ) :
    |circleChordLinear φ φ z|≤‖z‖ := by
  rw [circle_direction_linear_eq_inner]
  have unit : ‖circleMap 0 1 φ‖=1 := by simp [circleMap]
  simpa only [unit,one_mul] using abs_real_inner_le_norm (circleMap 0 1 φ) z

/-- Nonvanishing of all directional differentials detects actual full
rank in the two-dimensional plane. -/
theorem complex_real_linear_injective_of_directional_nonzero
    (D : ℂ →L[ℝ] ℂ)
    (directions : ∀ φ,(circleChordLinear φ φ).comp D≠0) : Injective D := by
  by_contra notInjective
  have notSurjective : ¬Surjective D := by
    intro onto
    exact notInjective (LinearMap.injective_iff_surjective.mpr onto)
  let K := LinearMap.range D.toLinearMap
  have notTop : K≠⊤ := fun equal => notSurjective (LinearMap.range_eq_top.mp equal)
  have orthogonalNontrivial : Kᗮ≠⊥ := by
    intro equal
    exact notTop (Submodule.orthogonal_eq_bot_iff.mp equal)
  obtain ⟨v,hv,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot orthogonalNontrivial
  apply directions v.arg
  ext z
  change circleChordLinear v.arg v.arg (D z)=0
  have orthogonal : inner ℝ v (D z)=0 :=
    (K.mem_orthogonal' v).mp hv (D z) (LinearMap.mem_range_self D.toLinearMap z)
  have normNonzero : ‖v‖≠0 := norm_ne_zero_iff.mpr nonzero
  apply (mul_eq_zero.mp (show ‖v‖*circleChordLinear v.arg v.arg (D z)=0 from ?_)).resolve_left normNonzero
  rw [circle_direction_linear_apply,mul_add,←mul_assoc,←mul_assoc,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  simpa only [Complex.inner,mul_re,conj_re,conj_im,mul_neg,neg_mul,sub_neg_eq_add,mul_comm] using orthogonal

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.complex_real_linear_injective_of_directional_nonzero
