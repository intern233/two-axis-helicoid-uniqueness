import TwoAxisHelicoid.PaperCompactDoublePoleBridge
import TwoAxisHelicoid.PaperPoleProperRotation
import TwoAxisHelicoid.PaperMainTheorems

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix

/-- It suffices to establish the compact double-pole chart on the two-line class.
All further geometric and algebraic steps use the actual surface. -/
theorem theorem12_of_two_axis_compactDoublePoles
    (poles : ∀ s : PaperSurface, ContainsOrthogonalLines s.image →
      Nonempty (CompactDoublePoleModel s.position)) : Theorem12 := by
  apply theorem_1_2_of_two_axis_parts_2_3 theorem_1_2_given_asymptotic_helicoids
  intro s lines
  obtain ⟨A⟩ := poles s lines
  obtain ⟨B,_⟩ := s.compactDoublePoles_parts23 A
  exact ⟨B⟩

/-- The actual filled chart acquires a regular logarithmic difference after
an origin-fixing rotation of determinant one. -/
theorem PaperSurface.rotation_of_compactDoublePoles (s : PaperSurface)
    (A : CompactDoublePoleModel s.position) :
    ∃ (U : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (β : ℝ), (∀ v w, U v ⬝ᵥ U w = v ⬝ᵥ w) ∧
      LinearMap.det U.toLinearMap = 1 ∧ β ≠ 0 ∧
      HasDoublePolesWithDifference (fun w => U (A.spatial (A.chart.symm w))) β := by
  obtain ⟨B,hB,hpitch,_⟩ := s.compactDoublePoles_parts23 A
  obtain ⟨U,β,orth,det,hβ,chart⟩ := B.rotation_in_original_chart
  subst A
  refine ⟨U,β,orth,det,?_,chart⟩
  rcases hβ with rfl | rfl
  · exact hpitch
  · exact neg_ne_zero.mpr hpitch

end TwoAxisHelicoid.Paper
