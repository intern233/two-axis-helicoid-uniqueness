import TwoAxisHelicoid.PaperHorizontalAxisPrimitive
import TwoAxisHelicoid.PaperVerticalAxisEssential

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function

theorem paper_vertical_axis_period_primitive (s : PaperSurface)
    (axis : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position)
    (γ : ℝ → s.carrier) (closed : IsClosedEmbedding γ)
    (line : ∀ t, s.position (γ t)=![0,0,t])
    (ξ : ℝ → ℂ) (closedLift : IsClosedEmbedding ξ)
    (projection : ∀ t, periodTorusProjection s.modelTorus (ξ t)=
      s.topologicalCompactification (OnePoint.map γ
        (onePointRealOrientationCircle.symm (t : OrientationCircle))))
    (ω : ℂ) (member : ω∈s.modelTorus.lattice) (nonzero : ω≠0)
    (period : ∀ t, ξ (t+1)=ξ t+ω) :
    ∀ k : ℤ, ∀ ν∈s.modelTorus.lattice, ω=(k : ℝ) • ν → k=1 ∨ k= -1 := by
  let s' := s.transport swapFirstThirdFrame
  have horizontal (t : ℝ) : (![t,0,0] : Fin 3 → ℝ)∈range s'.position := by
    obtain ⟨q,hq⟩ := axis t
    refine ⟨q,?_⟩
    change swapFirstThirdFrame.homeo (s.position q)=_
    rw [hq,swapFirstThirdFrame_homeo]
    rfl
  have line' (t : ℝ) : s'.position (γ t)=![t,0,0] := by
    change swapFirstThirdFrame.homeo (s.position (γ t))=_
    rw [line,swapFirstThirdFrame_homeo]
    rfl
  exact paper_horizontal_axis_period_primitive s' horizontal γ closed line'
    ξ closedLift projection ω member nonzero period

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_vertical_axis_period_primitive
