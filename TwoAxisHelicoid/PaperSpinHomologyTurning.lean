import TwoAxisHelicoid.PaperLoopSingularClass
import TwoAxisHelicoid.PaperEmbeddedCurveTurning

/-! The literal relative-turning-plus-one formula through genuine singular
homology, including actual simple planar and essential periodic curves.
The mixed contractible/essential representative question still requires the
primitive-period theorem; no general homology quadratic form is assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology
open scoped Topology
set_option maxHeartbeats 1200000

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

theorem positiveDirection_relativeWinding_singular_homology
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (T w : C(unitInterval,Circle)) (hT : T 1=T 0) (hw : w 1=w 0)
    (hp : HasClosedPositiveDirectionLift L χ γ w) :
    (circleLoopWinding (circleLoopQuotient T w) (circleLoopQuotient_closed T w hT hw) : ZMod 2)+1=
      (circleLoopWinding T hT : ZMod 2)+
        singularHomologyCharacter L χ (torusLoopHomologyClass L γ)+1 := by
  rw [torusLoopHomologyClass_character_monodromy]
  exact positiveDirection_relativeWinding_fundamental_character L χ z γ T w hT hw hp

/-- A periodic plane curve determines an actual loop in the quotient torus. -/
def periodicPlaneCurveLoop (γ : ℝ → ℂ) (hγ : Continuous γ) (ν : L.lattice)
    (hp : ∀ t,γ (t+1)=γ t+ν.1) :
    Path (periodTorusProjection L (γ 0)) (periodTorusProjection L (γ 0)) where
  toFun s := periodTorusProjection L (γ s.1)
  continuous_toFun := QuotientAddGroup.continuous_mk.comp (hγ.comp continuous_subtype_val)
  source' := rfl
  target' := by
    change periodTorusProjection L (γ 1)=periodTorusProjection L (γ 0)
    rw [show γ 1=γ 0+ν.1 by simpa using hp 0,
      periodTorusProjection_add_lattice L _ _ ν.2]

theorem periodicPlaneCurveLoop_character (γ : ℝ → ℂ) (hγ : Continuous γ) (ν : L.lattice)
    (hp : ∀ t,γ (t+1)=γ t+ν.1) :
    singularHomologyCharacter L χ
      (torusLoopHomologyClass L (periodicPlaneCurveLoop L γ hγ ν hp))=χ ν := by
  let f : C(unitInterval,ℂ) := ⟨fun s => γ s.1,hγ.comp continuous_subtype_val⟩
  exact torusLoopHomologyClass_character_lift L χ (γ 0)
    (periodicPlaneCurveLoop L γ hγ ν hp) f rfl rfl ν (by simpa [f] using hp 0)

/-- For an actual regular simple periodic lift with nonzero period, the
manuscript's winding-plus-one is the homology character plus one. -/
theorem essential_curve_relativeWinding_homology
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (ν : L.lattice) (hν : ν.1≠0)
    (hperiod : ∀ t,γ (t+1)=γ t+ν.1) (hregular : ∀ t,deriv γ t≠0)
    (hsimple : ∀ t h : ℝ,h∈Ioo (0 : ℝ) 1 → γ (t+h)≠γ t)
    (w : C(unitInterval,Circle)) (hw : w 1=w 0)
    (hpositive : HasClosedPositiveDirectionLift L χ
      (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod) w) :
    (circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hregular) w)
      (circleLoopQuotient_closed _ w (regularCurveDirection_closed hγ hperiod hregular) hw) : ZMod 2)+1=
        singularHomologyCharacter L χ (torusLoopHomologyClass L
          (periodicPlaneCurveLoop L γ hγ.continuous ν hperiod))+1 := by
  rw [positiveDirection_relativeWinding_singular_homology L χ (γ 0) _ _ w
      (regularCurveDirection_closed hγ hperiod hregular) hw hpositive,
    essential_embedded_tangent_winding_even hγ hν hperiod hregular hsimple,zero_add]

/-- For an actual regular simple closed planar lift, the same literal
formula equals zero, including every choice of positive lifting field. -/
theorem planar_curve_relativeWinding_zero
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (hperiod : Function.Periodic γ 1)
    (hregular : ∀ t,deriv γ t≠0)
    (hsimple : ∀ t h : ℝ,h∈Ioo (0 : ℝ) 1 → γ (t+h)≠γ t)
    (w : C(unitInterval,Circle)) (hw : w 1=w 0)
    (hpositive : HasClosedPositiveDirectionLift L χ
      (periodicPlaneCurveLoop L γ hγ.continuous 0 (by simpa using hperiod)) w) :
    (circleLoopWinding (circleLoopQuotient (regularCurveDirection γ hγ hregular) w)
      (circleLoopQuotient_closed _ w
        (regularCurveDirection_closed hγ (ω:=0) (by simpa using hperiod) hregular) hw) : ZMod 2)+1=0 := by
  rw [positiveDirection_relativeWinding_singular_homology L χ (γ 0) _ _ w
      (regularCurveDirection_closed hγ (ω:=0) (by simpa using hperiod) hregular) hw hpositive,
    planar_embedded_tangent_winding_odd hγ hperiod hregular hsimple,
    periodicPlaneCurveLoop_character,map_zero]
  decide

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positiveDirection_relativeWinding_singular_homology
#print axioms TwoAxisHelicoid.Paper.essential_curve_relativeWinding_homology
#print axioms TwoAxisHelicoid.Paper.planar_curve_relativeWinding_zero
