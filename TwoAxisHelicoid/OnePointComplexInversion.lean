import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual inversion of the compactified complex plane, including the
exchange of zero and infinity. This is a topological construction. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Filter Bornology Function

def onePointComplexInv (p : OnePoint ℂ) : OnePoint ℂ :=
  p.elim (0 : ℂ) (fun z => if z=0 then OnePoint.infty else (z⁻¹ : ℂ))

@[simp] theorem onePointComplexInv_infty :
    onePointComplexInv OnePoint.infty=(0 : ℂ) := rfl

@[simp] theorem onePointComplexInv_zero :
    onePointComplexInv (0 : ℂ)=OnePoint.infty := by simp [onePointComplexInv]

theorem onePointComplexInv_coe {z : ℂ} (nonzero : z≠0) :
    onePointComplexInv z=(z⁻¹ : ℂ) := by simp [onePointComplexInv,nonzero]

theorem onePointComplexInv_involutive : Involutive onePointComplexInv := by
  intro p
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases zero : z=0
    · simp [zero]
    · rw [onePointComplexInv_coe zero,onePointComplexInv_coe (inv_ne_zero zero),inv_inv]

theorem onePointComplexInv_continuous : Continuous onePointComplexInv := by
  rw [continuous_iff_continuousAt]
  intro p
  induction p using OnePoint.rec with
  | infty =>
    apply OnePoint.continuousAt_infty'.mpr
    have inverse : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ))
        (coclosedCompact ℂ) (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
      rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
      exact OnePoint.continuous_coe.continuousAt.tendsto.comp tendsto_inv₀_cobounded
    apply inverse.congr'
    have outside : ∀ᶠ z : ℂ in coclosedCompact ℂ, z≠0 := by
      rw [coclosedCompact_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [outside] with z hz
    exact (onePointComplexInv_coe hz).symm
  | coe z =>
    apply OnePoint.continuousAt_coe.mpr
    by_cases zero : z=0
    · subst z
      rw [continuousAt_iff_punctured_nhds]
      have inverse : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ))
          (𝓝[≠] (0 : ℂ)) (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
        have inv : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] (0 : ℂ)) (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
          exact tendsto_inv₀_nhdsNE_zero
        exact OnePoint.tendsto_coe_infty.comp inv
      rw [Function.comp_apply,onePointComplexInv_zero]
      apply inverse.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (onePointComplexInv_coe hz).symm
    · have same : (fun z : ℂ => onePointComplexInv z)=ᶠ[𝓝 z]
          (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds zero] with w hw
        exact onePointComplexInv_coe hw
      exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ zero)).congr_of_eventuallyEq same

def onePointComplexInversion : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := onePointComplexInv
  invFun := onePointComplexInv
  left_inv := onePointComplexInv_involutive
  right_inv := onePointComplexInv_involutive
  continuous_toFun := onePointComplexInv_continuous
  continuous_invFun := onePointComplexInv_continuous

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.onePointComplexInversion
