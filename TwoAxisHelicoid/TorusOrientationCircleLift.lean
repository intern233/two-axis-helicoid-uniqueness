import TwoAxisHelicoid.TorusEssentialCircleProperLift
import TwoAxisHelicoid.PlaneOrientationRay

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Topology Real

theorem essential_orientation_circle_has_nonzero_period
    (L : PeriodPair) (u : C(OrientationCircle,PeriodTorus L)) (embedded : IsEmbedding u)
    (noLift : ¬∃ F : C(OrientationCircle,ℂ), periodTorusProjection L ∘ F=u) :
    ∃ ξ : ℝ → ℂ, IsClosedEmbedding ξ ∧
      (∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle)) ∧
      ∃ ω : ℂ, ω∈L.lattice ∧ ω≠0 ∧ ∀ t, ξ (t+1)=ξ t+ω := by
  let H := orientationCircleHomeomorph
  let v : C(Circle,PeriodTorus L) := ⟨u ∘ H.symm,u.continuous.comp H.symm.continuous⟩
  have noCircleLift : ¬∃ F : C(Circle,ℂ), periodTorusProjection L ∘ F=v := by
    rintro ⟨F,lift⟩
    apply noLift
    refine ⟨⟨F ∘ H,F.continuous.comp H.continuous⟩,?_⟩
    funext q
    have equal := congrFun lift (H q)
    simpa only [v,ContinuousMap.coe_mk,Function.comp_apply,H.symm_apply_apply] using equal
  obtain ⟨F,closed,projection,ω,lattice,nonzero,period,_⟩ :=
    essential_embedded_torus_circle_has_proper_line_lift L v
      (embedded.comp H.symm.isEmbedding) noCircleLift
  let ξ : ℝ → ℂ := fun t => F (2*π*t)
  have circle (t : ℝ) : H (t : OrientationCircle)=Circle.exp (2*π*t) := by
    simp only [H,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk,div_one]
  refine ⟨ξ,closed.comp (Homeomorph.mulLeft₀ (2*π : ℝ) (by positivity)).isClosedEmbedding,?_,
    ω,lattice,nonzero,?_⟩
  · intro t
    change periodTorusProjection L (F (2*π*t))=_
    rw [projection]
    change u (H.symm (Circle.exp (2*π*t)))=_
    rw [← circle,H.symm_apply_apply]
  · intro t
    change F (2*π*(t+1))=F (2*π*t)+ω
    rw [mul_add,mul_one,period]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.essential_orientation_circle_has_nonzero_period
