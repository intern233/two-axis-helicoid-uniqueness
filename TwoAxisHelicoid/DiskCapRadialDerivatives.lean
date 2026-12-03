module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

public section
namespace TwoAxisHelicoid
open Complex Set
open scoped InnerProductSpace

/-- The two endpoint velocities of an arc contained in a closed centered
disk have the correct weak radial signs. This uses one-sided tangent
vectors of the parameter interval, so both endpoint inequalities follow
from the disk bound on the actual positions. -/
theorem disk_cap_endpoint_radial_signs (γ : ℝ → ℂ)
    (d0 : DifferentiableAt ℝ γ 0) (d1 : DifferentiableAt ℝ γ 1)
    (disk : ∀ t∈Icc (0:ℝ) 1, ‖γ t‖≤‖γ 0‖ ∧ ‖γ t‖≤‖γ 1‖) :
    0≤⟪-γ 0,deriv γ 0⟫_ℝ ∧ 0≤⟪γ 1,deriv γ 1⟫_ℝ := by
  let K := Icc (0:ℝ) 1
  have extremum (a : ℝ) (h : ∀ t∈K, ‖γ t‖≤‖γ a‖) :
      IsMaxOn (fun t => ⟪γ a,γ t⟫_ℝ) K a := by
    apply isMaxOn_iff.mpr
    intro t ht
    rw [real_inner_self_eq_norm_sq,pow_two]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _))
  have left : (1:ℝ)-0∈posTangentConeAt K (0:ℝ) :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc (zero_le_one : (0:ℝ)≤1)])
  have right : (0:ℝ)-1∈posTangentConeAt K (1:ℝ) :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm,segment_eq_Icc (zero_le_one : (0:ℝ)≤1)])
  have d {a : ℝ} (da : DifferentiableAt ℝ γ a) :
      HasDerivWithinAt (fun t => ⟪γ a,γ t⟫_ℝ) ⟪γ a,deriv γ a⟫_ℝ K a :=
    ((innerSL ℝ (γ a)).hasFDerivAt.comp_hasDerivAt a da.hasDerivAt).hasDerivWithinAt
  have h0 := (extremum 0 (fun t ht => (disk t ht).1)).isLocalMaxOn.hasFDerivWithinAt_nonpos (d d0) left
  have h1 := (extremum 1 (fun t ht => (disk t ht).2)).isLocalMaxOn.hasFDerivWithinAt_nonpos (d d1) right
  rw [sub_zero,ContinuousLinearMap.toSpanSingleton_apply_one] at h0
  rw [zero_sub,ContinuousLinearMap.toSpanSingleton_apply,neg_smul,one_smul] at h1
  rw [inner_neg_left]
  exact ⟨neg_nonneg.mpr h0,neg_nonpos.mp h1⟩

/-- A measured nonzero radial component transfers transversality to any
parallel nonzero parameter velocity. -/
theorem cap_parallel_radial_ne_zero {n A B : ℂ} (b : B≠0) (parallel : (A/B).im=0)
    (transverse : ⟪n,A⟫_ℝ≠0) : ⟪n,B⟫_ℝ≠0 := by
  have scalar : A=(A/B).re • B := by
    rw [Complex.real_smul,show (((A/B).re:ℝ):ℂ)=A/B from Complex.ext rfl parallel.symm,div_mul_cancel₀ _ b]
  intro zero
  apply transverse
  calc ⟪n,A⟫_ℝ=⟪n,(A/B).re • B⟫_ℝ := congrArg (fun v : ℂ => ⟪n,v⟫_ℝ) scalar
       _=0 := by rw [real_inner_smul_right,zero,mul_zero]

end TwoAxisHelicoid
