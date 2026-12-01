import TwoAxisHelicoid.PaperTorusHomologyQuadratic
import TwoAxisHelicoid.PaperTorusSingularModTwo
import TwoAxisHelicoid.PaperSpinHomologyTurning
import TwoAxisHelicoid.EmbeddedTorusCirclePrimitive

/-! The manuscript's actual relative-winding formula on every regular
embedded closed torus curve expressed by its actual periodic plane lift.
It equals a single function on genuine singular H₁, so it is independent
of the positive lifting field and of the embedded representative. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped Topology
set_option maxHeartbeats 1400000
variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

theorem torus_embedded_lift_simple (γ : ℝ → ℂ)
    (u : OrientationCircle → PeriodTorus L) (hu : IsEmbedding u)
    (hprojection : ∀ t,periodTorusProjection L (γ t)=u (t : OrientationCircle)) :
    ∀ t h : ℝ,h∈Ioo (0 : ℝ) 1 → γ (t+h)≠γ t := by
  intro t h hh he
  have he' : u ((t+h : ℝ) : OrientationCircle)=u (t : OrientationCircle) := by
    rw [← hprojection,← hprojection,he]
  have hquot := hu.injective he'
  rw [AddCircle.coe_add] at hquot
  have hc : (h : OrientationCircle)=0 := add_left_cancel (hquot.trans (add_zero _).symm)
  exact hh.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hh.1.le,hh.2⟩).mp hc)

/-- Literal wind(γ',v)+1 agrees with a well-defined function of actual
singular homology, for every positive lifting direction v. -/
theorem embedded_torus_curve_winding_quadratic
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (ν : L.lattice)
    (hperiod : ∀ t,γ (t+1)=γ t+ν.1) (hregular : ∀ t,deriv γ t≠0)
    (u : OrientationCircle → PeriodTorus L) (hu : IsEmbedding u)
    (hprojection : ∀ t,periodTorusProjection L (γ t)=u (t : OrientationCircle))
    (w : C(unitInterval,Circle)) (hw : w 1=w 0)
    (hpositive : HasClosedPositiveDirectionLift L χ
      (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod) w) :
    (circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hregular) w)
      (circleLoopQuotient_closed _ w (regularCurveDirection_closed hγ hperiod hregular) hw) : ZMod 2)+1=
      torusHomologySpinQuadratic L χ (torusLoopHomologyClass L
        (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod)) := by
  let f : C(unitInterval,ℂ) := ⟨fun s => γ s.1,hγ.continuous.comp continuous_subtype_val⟩
  have hf : periodTorusProjection L ∘ f=periodicPlaneCurveLoop L γ hγ.continuous ν hperiod := rfl
  have h1 : f 1=γ 0+ν.1 := by simpa [f] using hperiod 0
  have hs := torus_embedded_lift_simple L γ u hu hprojection
  by_cases hz : ν=0
  · subst ν
    have hc : torusLoopHomologyClass L (periodicPlaneCurveLoop L γ hγ.continuous 0 hperiod)=0 :=
      (torusLoopHomologyClass_eq_zero_iff_twice L (γ 0) _ f hf rfl 0 h1).mpr ⟨0,by simp⟩
    rw [hc,torusHomologySpinQuadratic_zero]
    exact planar_curve_relativeWinding_zero L χ γ hγ (by simpa using hperiod) hregular hs w hw hpositive
  · have hν : ν.1≠0 := fun he => hz (Subtype.ext he)
    have hp := embedded_torus_circle_period_primitive L u hu γ hγ.continuous hprojection ν.1 hν hperiod
    have hc := torusLoopHomologyClass_ne_zero_of_primitive L (γ 0) _ f hf rfl ν h1 hp
    rw [torusHomologySpinQuadratic_nonzero L χ hc]
    exact essential_curve_relativeWinding_homology L χ γ hγ ν hν hperiod hregular hs w hw hpositive

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.embedded_torus_curve_winding_quadratic
