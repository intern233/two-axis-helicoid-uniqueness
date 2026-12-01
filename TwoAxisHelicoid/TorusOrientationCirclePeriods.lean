import TwoAxisHelicoid.TorusContinuousPeriodAction

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

/-- Every actual continuous circle map, including a null-homotopic one,
has an actual continuous real-parameter lift and actual lattice period. -/
theorem continuous_torus_orientation_circle_period
    (L : PeriodPair) (u : C(OrientationCircle,PeriodTorus L)) :
    ∃ ξ : ℝ → ℂ, Continuous ξ ∧
      (∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle)) ∧
      ∃ ω : ℂ, ω∈L.lattice ∧ ∀ t, ξ (t+1)=ξ t+ω := by
  let h : C(ℝ,PeriodTorus L) := ⟨fun t => u (t : OrientationCircle),
    u.continuous.comp QuotientAddGroup.continuous_mk⟩
  obtain ⟨z,hz⟩ := (Quotient.mk_surjective : Surjective (periodTorusProjection L)) (h 0)
  obtain ⟨ξ,⟨_,lift⟩,_⟩ :=
    (periodTorusProjection_isCoveringMap L).existsUnique_continuousMap_lifts h 0 z hz
  have projection (t : ℝ) : periodTorusProjection L (ξ t)=u (t : OrientationCircle) := congrFun lift t
  let ω := ξ 1-ξ 0
  have member : ω∈L.lattice := (periodTorusProjection_eq_iff L _ _).mp (by
    rw [projection,projection]
    congr 1
    exact (AddCircle.coe_period (1 : ℝ)).symm)
  refine ⟨ξ,ξ.continuous,projection,ω,member,?_⟩
  intro t
  have equal := (periodTorusProjection_isCoveringMap L).eq_of_comp_eq
    (ξ.continuous.comp (continuous_id.add continuous_const))
    (ξ.continuous.add continuous_const) (by
      funext r
      change periodTorusProjection L (ξ (r+1))=periodTorusProjection L (ξ r+ω)
      rw [periodTorusProjection_add_lattice L _ _ member,projection,projection,AddCircle.coe_add_period])
    0 (by dsimp [ω]; simp)
  exact congrFun equal t

theorem zero_period_orientation_circle_has_closed_lift
    (L : PeriodPair) (u : OrientationCircle → PeriodTorus L)
    (ξ : ℝ → ℂ) (continuous : Continuous ξ)
    (projection : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (periodic : Periodic ξ 1) :
    ∃ F : C(OrientationCircle,ℂ), periodTorusProjection L ∘ F=u := by
  refine ⟨⟨periodic.lift,continuous_coinduced_dom.mpr continuous⟩,?_⟩
  funext q
  obtain ⟨t,rfl⟩ := (Quotient.mk_surjective : Surjective ((↑) : ℝ → OrientationCircle)) q
  exact projection t

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.continuous_torus_orientation_circle_period
#print axioms TwoAxisHelicoid.zero_period_orientation_circle_has_closed_lift
