import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory Measure Topology
open scoped NNReal ENNReal

/-- Almost every level of a real Lipschitz parametrization has a countable
fiber, including for maps that fail to be differentiable on a null set. -/
theorem ae_countable_real_lipschitz_fibers {f : ℝ → ℝ} {K : ℝ≥0} (lip : LipschitzWith K f) :
    ∀ᵐ t : ℝ, (f ⁻¹' {t}).Countable := by
  let N := {x : ℝ | ¬ DifferentiableAt ℝ f x}
  let C := {x : ℝ | DifferentiableAt ℝ f x ∧ deriv f x = 0}
  have n0 : volume N = 0 := ae_iff.mp (lip.ae_differentiableAt (μ := volume))
  have bN : volume (f '' N) = 0 := by
    have est := lip.hausdorffMeasure_image_le (d := 1) (by norm_num) N
    rw [hausdorffMeasure_real,n0,mul_zero] at est
    exact nonpos_iff_eq_zero.mp est
  have bC : volume (f '' C) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    · intro x hx
      have der := hx.1.hasDerivAt
      rw [hx.2] at der
      exact (by simpa using der.hasFDerivAt : HasFDerivAt f 0 x).hasFDerivWithinAt
    · intro x _
      simp
  have notN : ∀ᵐ t : ℝ, t ∉ f '' N := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using bN
  have notC : ∀ᵐ t : ℝ, t ∉ f '' C := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using bC
  filter_upwards [notN,notC] with t hn hc
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_nhdsNE.mpr
  intro x hx
  have eq : f x = t := hx
  have differentiable : DifferentiableAt ℝ f x := by
    by_contra h
    exact hn ⟨x,h,eq⟩
  have nonzero : deriv f x ≠ 0 := fun h => hc ⟨x,⟨differentiable,h⟩,eq⟩
  rw [inf_principal_eq_bot]
  exact differentiable.hasDerivAt.eventually_ne nonzero

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ae_countable_real_lipschitz_fibers
