import TwoAxisHelicoid.PaperTwoAxisIndependentPeriods
import TwoAxisHelicoid.PaperVerticalAxisPrimitive

/-! Actual primitive independent periods of the raw two straight axes.
These are periods in the topological torus, not helicoid pitches. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function

theorem paper_two_axes_primitive_topological_periods (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position) :
    ∃ (γX γZ : ℝ → s.carrier) (ξX ξZ : ℝ → ℂ) (v w : ℂ),
      IsClosedEmbedding γX ∧ IsClosedEmbedding γZ ∧
      (∀ t, s.position (γX t)=![t,0,0]) ∧
      (∀ t, s.position (γZ t)=![0,0,t]) ∧
      IsClosedEmbedding ξX ∧ IsClosedEmbedding ξZ ∧
      (∀ t, periodTorusProjection s.modelTorus (ξX t)=
        s.topologicalCompactification (OnePoint.map γX
          (onePointRealOrientationCircle.symm (t : OrientationCircle)))) ∧
      (∀ t, periodTorusProjection s.modelTorus (ξZ t)=
        s.topologicalCompactification (OnePoint.map γZ
          (onePointRealOrientationCircle.symm (t : OrientationCircle)))) ∧
      v∈s.modelTorus.lattice ∧ w∈s.modelTorus.lattice ∧
      (∀ t, ξX (t+1)=ξX t+v) ∧ (∀ t, ξZ (t+1)=ξZ t+w) ∧
      LinearIndependent ℝ ![v,w] ∧
      (∀ k : ℤ, ∀ ν∈s.modelTorus.lattice, v=(k : ℝ) • ν → k=1 ∨ k= -1) ∧
      (∀ k : ℤ, ∀ ν∈s.modelTorus.lattice, w=(k : ℝ) • ν → k=1 ∨ k= -1) := by
  obtain ⟨γX,γZ,ξX,ξZ,v,w,cX,cZ,lineX,lineZ,liftX,liftZ,pX,pZ,mV,mW,stepX,stepZ,independent⟩ :=
    paper_two_axes_independent_topological_periods s horizontal vertical
  have vne : v≠0 := by simpa using independent.ne_zero 0
  have wne : w≠0 := by simpa using independent.ne_zero 1
  exact ⟨γX,γZ,ξX,ξZ,v,w,cX,cZ,lineX,lineZ,liftX,liftZ,pX,pZ,mV,mW,stepX,stepZ,independent,
    paper_horizontal_axis_period_primitive s horizontal γX cX lineX ξX liftX pX v mV vne stepX,
    paper_vertical_axis_period_primitive s vertical γZ cZ lineZ ξZ liftZ pZ w mW wne stepZ⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_two_axes_primitive_topological_periods
