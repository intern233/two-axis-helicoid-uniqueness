import TwoAxisHelicoid.OrientationCircleDecreasingLift
import TwoAxisHelicoid.TorusReflectionCircleLine
import TwoAxisHelicoid.IndependentPeriodicCurvesIntersect

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

/-- An actual plane lift of a circle reversed by the actual torus
reflection meets that reflection's fixed line at most once, once it
meets it at all. This is strict real monotonicity of the actual lift. -/
theorem reflected_circle_plane_line_unique_intersection
    (L : PeriodPair) (f : PeriodTorus L → PeriodTorus L)
    (G : ℂ → ℂ) (continuousG : Continuous G)
    (liftG : ∀ z, periodTorusProjection L (G z)=f (periodTorusProjection L z))
    (A : Set ℂ) (fixedLine : ∀ z, G z=z ↔ z∈A)
    (u : OrientationCircle → PeriodTorus L) (injectiveU : Injective u)
    (k : OrientationCircle → OrientationCircle) (injectiveK : Injective k)
    (reverse : HasOrientationCircleDegree k (-1)) (equivariance : ∀ c, f (u c)=u (k c))
    (η : ℝ → ℂ) (continuousη : Continuous η) (injectiveη : Injective η)
    (projection : ∀ t, periodTorusProjection L (η t)=u (t : OrientationCircle))
    (t : ℝ) (meeting : η t∈A) :
    ∀ r : ℝ, η r∈A ↔ r=t := by
  have fixedAtT : G (η t)=η t := (fixedLine _).mpr meeting
  have fixedCircle : k (t : OrientationCircle)=(t : OrientationCircle) := by
    apply injectiveU
    rw [← equivariance,← projection,← liftG,fixedAtT]
  obtain ⟨ρ,continuousρ,decreasing,atT,liftρ⟩ :=
    decreasing_orientation_circle_lift_fixed_parameter k injectiveK reverse t fixedCircle
  have image : G ∘ η=η ∘ ρ := (periodTorusProjection_isCoveringMap L).eq_of_comp_eq
    (continuousG.comp continuousη) (continuousη.comp continuousρ) (by
      funext r
      change periodTorusProjection L (G (η r))=periodTorusProjection L (η (ρ r))
      rw [liftG,projection,projection,equivariance,liftρ]) t (by
        change G (η t)=η (ρ t)
        rw [fixedAtT,atT])
  intro r
  constructor
  · intro meetingR
    have fixedAtR : G (η r)=η r := (fixedLine _).mpr meetingR
    have fixedParameter : ρ r=r := injectiveη ((congrFun image r).symm.trans fixedAtR)
    rcases lt_trichotomy r t with less|equal|greater
    · have impossible := decreasing less
      rw [atT,fixedParameter] at impossible
      exact (lt_asymm less impossible).elim
    · exact equal
    · have impossible := decreasing greater
      rw [atT,fixedParameter] at impossible
      exact (lt_asymm greater impossible).elim
  · rintro rfl
    exact meeting

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.reflected_circle_plane_line_unique_intersection
