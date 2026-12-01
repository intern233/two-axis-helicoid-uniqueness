import TwoAxisHelicoid.TorusEssentialCircleLift

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function Filter Real

theorem bounded_periodic_lift_is_proper
    (F : ℝ → ℂ) (continuous : Continuous F) (ω : ℂ) (nonzero : ω≠0)
    (P : ℝ) (positive : 0<P) (B : ℝ)
    (bound : ∀ t, ‖F t-(t/P) • ω‖≤B) : IsProperMap F := by
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨continuous,Filter.tendsto_cocompact_cocompact_of_norm ?_⟩
  intro ε
  refine ⟨(ε+B+1)*P/‖ω‖,?_⟩
  intro t large
  have normPositive : 0<‖ω‖ := norm_pos_iff.mpr nonzero
  have estimate : ‖t‖/P*‖ω‖≤‖F t‖+B := by
    calc
      ‖t‖/P*‖ω‖ = ‖(t/P) • ω‖ := by rw [norm_smul,norm_div,Real.norm_of_nonneg positive.le]
      _ = ‖F t-(F t-(t/P) • ω)‖ := by congr 1; abel
      _ ≤ ‖F t‖+‖F t-(t/P) • ω‖ := norm_sub_le _ _
      _ ≤ ‖F t‖+B := add_le_add le_rfl (bound t)
  have scaled : (ε+B+1)*P<‖t‖*‖ω‖ := (div_lt_iff₀ normPositive).mp large
  have reduced : ε+B+1<‖t‖/P*‖ω‖ := by
    apply (lt_div_iff₀ positive).mpr at scaled
    convert scaled using 1
    ring
  linarith

theorem essential_embedded_torus_circle_has_proper_line_lift
    (L : PeriodPair) (u : C(Circle,PeriodTorus L)) (embedded : IsEmbedding u)
    (noLift : ¬∃ G : C(Circle,ℂ), periodTorusProjection L ∘ G=u) :
    ∃ F : ℝ → ℂ, IsClosedEmbedding F ∧
      (∀ t, periodTorusProjection L (F t)=u (Circle.exp t)) ∧
      ∃ ω : ℂ, ω∈L.lattice ∧ ω≠0 ∧
        (∀ t, F (t+2*π)=F t+ω) ∧
        ∃ B : ℝ, ∀ t, ‖F t-(t/(2*π)) • ω‖≤B := by
  obtain ⟨F,continuous,projection,ω,lattice,nonzero,period,B,bound⟩ :=
    essential_torus_circle_has_nonzero_periodic_lift L u noLift
  let remainder : ℝ → ℂ := fun t => F t-(t/(2*π)) • ω
  have periodicR : Periodic remainder (2*π) := by
    intro t
    dsimp [remainder]
    rw [period,add_div,div_self (by positivity : 2*π≠0)]
    push_cast
    ring
  have injective : Injective F := by
    intro a b equal
    have exponent : Circle.exp a=Circle.exp b := embedded.injective
      ((projection a).symm.trans ((congrArg (periodTorusProjection L) equal).trans (projection b)))
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp exponent
    have remainderEqual : remainder a=remainder b := by
      rw [hn]
      exact periodicR.int_mul n b
    change F a-(a/(2*π)) • ω=F b-(b/(2*π)) • ω at remainderEqual
    rw [equal] at remainderEqual
    have scalars : (a/(2*π)) • ω=(b/(2*π)) • ω := (sub_right_inj).mp remainderEqual
    have quotient : a/(2*π)=b/(2*π) := (smul_left_injective ℝ nonzero) scalars
    exact (div_left_inj' (by positivity : 2*π≠0)).mp quotient
  have proper := bounded_periodic_lift_is_proper F continuous ω nonzero (2*π)
    (by positivity) B bound
  exact ⟨F,.of_continuous_injective_isClosedMap continuous injective proper.isClosedMap,
    projection,ω,lattice,nonzero,period,B,bound⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.bounded_periodic_lift_is_proper
#print axioms TwoAxisHelicoid.essential_embedded_torus_circle_has_proper_line_lift
