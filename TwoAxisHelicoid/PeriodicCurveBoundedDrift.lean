import TwoAxisHelicoid.TorusContinuousPeriodAction

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

theorem periodic_complex_curve_has_bounded_drift
    (ξ : ℝ → ℂ) (continuous : Continuous ξ) (ω : ℂ)
    (period : ∀ t, ξ (t+1)=ξ t+ω) :
    ∃ B : ℝ, ∀ t, ‖ξ t-t • ω‖≤B := by
  let : Fact (0<(1 : ℝ)) := ⟨zero_lt_one⟩
  let r : ℝ → ℂ := fun t => ξ t-t • ω
  have cr : Continuous r := continuous.sub (continuous_id.smul continuous_const)
  have pr : Periodic r 1 := by
    intro t
    change ξ (t+1)-(t+1) • ω=ξ t-t • ω
    rw [period,add_smul,one_smul]
    abel
  have cl : Continuous pr.lift := continuous_coinduced_dom.mpr cr
  obtain ⟨B,bound⟩ := (isCompact_range cl).isBounded.exists_norm_le
  exact ⟨B,fun t => bound _ (mem_range_self (t : AddCircle (1 : ℝ)))⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.periodic_complex_curve_has_bounded_drift
