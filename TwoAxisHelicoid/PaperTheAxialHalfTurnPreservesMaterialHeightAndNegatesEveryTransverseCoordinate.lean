import TwoAxisHelicoid.PaperTheTrueTransverseAxisGivesARealAndReflectionEquivariantComplexCoordinateInTheNormalPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace

/-- The actual half turn around the concentration axis preserves its
physical height and negates every linear transverse coordinate vanishing
on that axis. -/
theorem the_actual_axial_half_turn_preserves_height_and_negates_transverse_coordinates
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position){m:E3}(axis:m=e1 ∨ m=e3)
    (P:E3→L[ℝ]ℂ)(pm:P m=0):
    let X:=coordinateToEuclidean ∘ s.position
    ∃F:s.carrier≃ₜs.carrier,∀q,P (X (F q))= -P (X q) ∧ inner ℝ m (X (F q))=inner ℝ m (X q):=by
  intro X
  obtain ⟨f,g,_,_,fx,gz,_,_,_⟩:=paper_two_axis_curvature_halfTurn_invariance s horizontal vertical
  rcases axis with rfl|rfl
  · refine ⟨f,?_⟩
    intro q
    have h(v:E3):inner ℝ e1 v=v 0:=by simp [inner_eq_dot,e1,dotProduct,Fin.sum_univ_three]
    have law:X (f q)=(2*(X q) 0) • e1-X q:=by
      change coordinateToEuclidean (s.position (f q))=_
      rw [fx]
      apply PiLp.ext
      intro k
      fin_cases k <;> simp [X,e1,halfTurnX]; ring
    rw [law,map_sub,map_smul,pm,smul_zero,zero_sub,h,h]
    constructor
    · rfl
    · simp [e1];ring
  · refine ⟨g,?_⟩
    intro q
    have h(v:E3):inner ℝ e3 v=v 2:=by simp [inner_eq_dot,e3,dotProduct,Fin.sum_univ_three]
    have law:X (g q)=(2*(X q) 2) • e3-X q:=by
      change coordinateToEuclidean (s.position (g q))=_
      rw [gz]
      apply PiLp.ext
      intro k
      fin_cases k <;> simp [X,e3,halfTurnZ]; ring
    rw [law,map_sub,map_smul,pm,smul_zero,zero_sub,h,h]
    constructor
    · rfl
    · simp [e3];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_axial_half_turn_preserves_height_and_negates_transverse_coordinates

