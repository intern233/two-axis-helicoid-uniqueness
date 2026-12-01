import TwoAxisHelicoid.TorusActualLifts

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

theorem torus_involution_fixed_point_has_involutive_plane_lift
    (L : PeriodPair) (f : PeriodTorus L ≃ₜ PeriodTorus L) (involutive : Involutive f)
    (z : ℂ) (fixed : f (periodTorusProjection L z)=periodTorusProjection L z) :
    ∃ G : ℂ ≃ₜ ℂ, Involutive G ∧ G z=z ∧
      ∀ w, periodTorusProjection L (G w)=f (periodTorusProjection L w) := by
  obtain ⟨F,continuous,atBase,lift⟩ := torus_continuous_map_has_lift L L f.continuous z z fixed.symm
  have square : F ∘ F=id := (periodTorusProjection_isCoveringMap L).eq_of_comp_eq
    (continuous.comp continuous) continuous_id (by
      funext w
      change periodTorusProjection L (F (F w))=periodTorusProjection L w
      rw [lift,lift,involutive]) z (by change F (F z)=z; rw [atBase,atBase])
  have inv : Involutive F := congrFun square
  let G : ℂ ≃ₜ ℂ := {
    toFun := F,invFun := F,left_inv := inv,right_inv := inv
    continuous_toFun := continuous,continuous_invFun := continuous }
  exact ⟨G,inv,atBase,lift⟩

theorem involutive_plane_lift_fixes_lifted_circle
    (L : PeriodPair) (f : PeriodTorus L → PeriodTorus L)
    (G : ℂ → ℂ) (continuousG : Continuous G)
    (liftG : ∀ z, periodTorusProjection L (G z)=f (periodTorusProjection L z))
    (ξ : ℝ → ℂ) (continuousξ : Continuous ξ)
    (fixedCircle : ∀ t, f (periodTorusProjection L (ξ t))=periodTorusProjection L (ξ t))
    (r : ℝ) (fixedPoint : G (ξ r)=ξ r) : ∀ t, G (ξ t)=ξ t := by
  have equal : G ∘ ξ=ξ := (periodTorusProjection_isCoveringMap L).eq_of_comp_eq
    (continuousG.comp continuousξ) continuousξ (by
      funext t
      change periodTorusProjection L (G (ξ t))=periodTorusProjection L (ξ t)
      rw [liftG,fixedCircle]) r fixedPoint
  exact congrFun equal

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.torus_involution_fixed_point_has_involutive_plane_lift
#print axioms TwoAxisHelicoid.involutive_plane_lift_fixes_lifted_circle
