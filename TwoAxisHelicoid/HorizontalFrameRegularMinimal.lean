import TwoAxisHelicoid.HorizontalBridgeCoordinates
import TwoAxisHelicoid.OrthogonalMeanCurvature

namespace TwoAxisHelicoid
open Complex Set Matrix
open scoped ContDiff ComplexConjugate

/-- The actual regular minimal surface remains regular and minimal
under the bridge's constructed horizontal coordinates, in the same
original manifold charts. -/
theorem line_axis_coordinates_regular_minimal {M : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (u : ℂ) (unit : ‖u‖=1) (c : Fin 3 → ℝ) :
    let Z := lineAxisCoordinates u unit c ∘ Y
    Continuous Z ∧ (∀ q, RegularImmersionChart Z (chartAt ℂ q)) ∧
      ∀ q, coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0 := by
  intro Z
  let L := unitVerticalRotation (conj u) (by simpa using unit)
  have formula (q : M) : Z q=(-L c)+L (Y q) := by
    change L (Y q-c)= -L c+L (Y q)
    rw [map_sub]
    abel
  refine ⟨(lineAxisCoordinates u unit c).continuous.comp continuousY,?_,?_⟩
  · intro q z hz
    obtain ⟨smooth,injective⟩ := regular q z hz
    have derivative := (L.hasFDerivAt.comp z
      (smooth.differentiableAt (by simp)).hasFDerivAt).const_add (-L c)
    have equal : (Z ∘ (chartAt ℂ q).symm)=
        fun w => (-L c)+L ((Y ∘ (chartAt ℂ q).symm) w) := by
      funext w
      exact formula _
    rw [equal]
    refine ⟨contDiffAt_const.add (L.contDiff.contDiffAt.comp z smooth),?_⟩
    have formulaDerivative := derivative.fderiv
    simp only [Function.comp_def] at formulaDerivative
    simp only [Function.comp_def]
    rw [formulaDerivative]
    exact L.injective.comp injective
  · intro q
    have equal : (Z ∘ (chartAt ℂ q).symm)=
        fun w => (-L c)+L ((Y ∘ (chartAt ℂ q).symm) w) := by
      funext w
      exact formula _
    rw [equal]
    exact coordinate_minimal_orthogonal_affine L
      (verticalRotation_preserves_dot (by simpa using unit)) (-L c) (minimal q)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.line_axis_coordinates_regular_minimal
