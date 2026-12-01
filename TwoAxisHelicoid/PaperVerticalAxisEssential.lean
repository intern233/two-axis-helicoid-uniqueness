import TwoAxisHelicoid.PaperAxisEssential
import TwoAxisHelicoid.PaperTwoLinesGeometry

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Matrix Function

/-- Swapping coordinates is an actual Euclidean frame, used only to
apply the finite-axis reflection-chart proof to the other axis. -/
def swapFirstThirdFrame : HelicoidSpatialFrame := by
  let A : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := {
    toFun := fun x => ![x 2,x 1,x 0]
    invFun := fun x => ![x 2,x 1,x 0]
    left_inv := by intro x; ext j; fin_cases j <;> rfl
    right_inv := by intro x; ext j; fin_cases j <;> rfl
    map_add' := by intro x y; ext j; fin_cases j <;> rfl
    map_smul' := by intro r x; ext j; fin_cases j <;> rfl }
  refine ⟨A.toContinuousLinearEquiv,?_,0⟩
  intro x y
  change ![x 2,x 1,x 0] ⬝ᵥ ![y 2,y 1,y 0]=x ⬝ᵥ y
  simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  ring

@[simp] theorem swapFirstThirdFrame_homeo (x : Fin 3 → ℝ) :
    swapFirstThirdFrame.homeo x=![x 2,x 1,x 0] := by
  change 0+![x 2,x 1,x 0]=_
  exact zero_add _

theorem paper_vertical_axis_essential_compactification (s : PaperSurface)
    (axis : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position) :
    ∃ γ : ℝ → s.carrier, IsClosedEmbedding γ ∧
      (∀ t, s.position (γ t)=![0,0,t]) ∧
      ¬∃ F : OnePoint ℝ → ℂ, Continuous F ∧
        ∀ z, periodTorusProjection s.modelTorus (F z)=
          s.topologicalCompactification (OnePoint.map γ z) := by
  let s' := s.transport swapFirstThirdFrame
  have horizontal (t : ℝ) : (![t,0,0] : Fin 3 → ℝ)∈range s'.position := by
    obtain ⟨q,hq⟩ := axis t
    refine ⟨q,?_⟩
    change swapFirstThirdFrame.homeo (s.position q)=_
    rw [hq,swapFirstThirdFrame_homeo]
    rfl
  obtain ⟨γ,closed,line,_,essential⟩ := paper_axis_essential_compactification s' horizontal
  refine ⟨γ,closed,?_,essential⟩
  intro t
  have coordinates := line t
  change swapFirstThirdFrame.homeo (s.position (γ t))=![t,0,0] at coordinates
  rw [swapFirstThirdFrame_homeo] at coordinates
  ext j
  fin_cases j
  · exact congrFun coordinates 2
  · exact congrFun coordinates 1
  · exact congrFun coordinates 0

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_vertical_axis_essential_compactification
