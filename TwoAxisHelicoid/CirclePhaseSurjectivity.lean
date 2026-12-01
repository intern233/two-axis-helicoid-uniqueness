import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

set_option autoImplicit false
namespace TwoAxisHelicoid
open Function

/-- A continuous monotone lift advancing by one positive period is
surjective. No strict monotonicity is required. -/
theorem monotone_period_lift_surjective {ψ : ℝ → ℝ} {T : ℝ}
    (positive : 0<T) (continuousψ : Continuous ψ) (monotone : Monotone ψ)
    (period : ∀ x,ψ (x+T)=ψ x+T) : Surjective ψ := by
  let F : CircleDeg1Lift := ⟨⟨fun x => ψ (T*x)/T,by
    intro x y ordered
    exact div_le_div_of_nonneg_right (monotone (mul_le_mul_of_nonneg_left ordered positive.le)) positive.le⟩,
    by
      intro x
      change ψ (T*(x+1))/T=ψ (T*x)/T+1
      rw [show T*(x+1)=T*x+T by ring,period]
      field_simp⟩
  have continuousF : Continuous F :=
    (continuousψ.comp (continuous_const.mul continuous_id)).div_const T
  have onto : Surjective F := F.continuous_iff_surjective.mp continuousF
  intro y
  obtain ⟨x,equal⟩ := onto (y/T)
  refine ⟨T*x,?_⟩
  change ψ (T*x)/T=y/T at equal
  exact (div_left_inj' positive.ne').mp equal

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.monotone_period_lift_surjective
