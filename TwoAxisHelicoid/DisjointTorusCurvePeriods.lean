import TwoAxisHelicoid.IndependentPeriodicCurvesIntersect
import TwoAxisHelicoid.TorusOrientationCirclePeriods

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

theorem disjoint_torus_curves_periods_dependent
    (L : PeriodPair) (u v : OrientationCircle → PeriodTorus L)
    (disjoint : Disjoint (range u) (range v))
    (ξ η : ℝ → ℂ) (cξ : Continuous ξ) (cη : Continuous η)
    (pξ : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (pη : ∀ t, periodTorusProjection L (η t)=v (t : OrientationCircle))
    (a b : ℂ) (stepξ : ∀ t, ξ (t+1)=ξ t+a) (stepη : ∀ t, η (t+1)=η t+b) :
    ¬LinearIndependent ℝ ![a,b] := by
  intro independent
  obtain ⟨r,t,equal⟩ := independent_periodic_plane_curves_intersect ξ η cξ cη a b stepξ stepη independent
  have same : u (r : OrientationCircle)=v (t : OrientationCircle) :=
    (pξ r).symm.trans ((congrArg (periodTorusProjection L) equal).trans (pη t))
  exact Set.disjoint_left.mp disjoint (mem_range_self _) ⟨(t : OrientationCircle),same.symm⟩

theorem two_independent_periods_force_common_dependent_zero
    (v w ω : ℂ) (independent : LinearIndependent ℝ ![v,w])
    (first : ¬LinearIndependent ℝ ![v,ω]) (second : ¬LinearIndependent ℝ ![w,ω]) : ω=0 := by
  by_contra nonzero
  have multiples (a : ℂ) (dependent : ¬LinearIndependent ℝ ![a,ω]) :
      ∃ r : ℝ, r • ω=a := by
    rw [linearIndependent_fin2] at dependent
    push Not at dependent
    exact dependent nonzero
  obtain ⟨a,va⟩ := multiples v first
  obtain ⟨b,wb⟩ := multiples w second
  have bne : b≠0 := by
    intro zero
    have wzero : w=0 := by rw [zero,zero_smul] at wb; exact wb.symm
    exact (by simpa using independent.ne_zero 1 : w≠0) wzero
  apply (linearIndependent_fin2.mp independent).2 (a/b)
  change (a/b) • w=v
  rw [← wb,smul_smul,div_mul_cancel₀ _ bne,va]

/-- An arbitrary continuous circle disjoint from two actual independent
torus periods has an actual closed lift to the plane. The circle need
not be simple, regular, smooth, or essential. -/
theorem circle_avoiding_independent_torus_curves_has_closed_lift
    (L : PeriodPair) (u v : OrientationCircle → PeriodTorus L)
    (ξ η : ℝ → ℂ) (cξ : Continuous ξ) (cη : Continuous η)
    (pξ : ∀ t, periodTorusProjection L (ξ t)=u (t : OrientationCircle))
    (pη : ∀ t, periodTorusProjection L (η t)=v (t : OrientationCircle))
    (a b : ℂ) (stepξ : ∀ t, ξ (t+1)=ξ t+a) (stepη : ∀ t, η (t+1)=η t+b)
    (independent : LinearIndependent ℝ ![a,b])
    (h : C(OrientationCircle,PeriodTorus L))
    (first : Disjoint (range u) (range h)) (second : Disjoint (range v) (range h)) :
    ∃ F : C(OrientationCircle,ℂ), periodTorusProjection L ∘ F=h := by
  obtain ⟨ζ,cζ,pζ,ω,_,stepζ⟩ := continuous_torus_orientation_circle_period L h
  have zero := two_independent_periods_force_common_dependent_zero a b ω independent
    (disjoint_torus_curves_periods_dependent L u h first ξ ζ cξ cζ pξ pζ a ω stepξ stepζ)
    (disjoint_torus_curves_periods_dependent L v h second η ζ cη cζ pη pζ b ω stepη stepζ)
  exact zero_period_orientation_circle_has_closed_lift L h ζ cζ pζ
    (fun t => by simpa only [zero,add_zero] using stepζ t)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.disjoint_torus_curves_periods_dependent
#print axioms TwoAxisHelicoid.two_independent_periods_force_common_dependent_zero
#print axioms TwoAxisHelicoid.circle_avoiding_independent_torus_curves_has_closed_lift
