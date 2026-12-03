import TwoAxisHelicoid.PaperOriginalSheetWeakEquation
import TwoAxisHelicoid.PaperFCSGroundStateEnergy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Metric MeasureTheory InnerProductSpace
open scoped ContDiff

/-- Local analytic two-graph comparison, stated in the exact three scalar coefficients of physical normal area. -/
def ExactOrderedAreaJacobiComparison : Prop :=
  ∀ (Y:ℂ→Fin 3→ℝ) (r:ℝ),0<r →
    (∀ z∈ball (0:ℂ) r,(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
    (∀ ε>0,∃ u v:ℂ→ℝ,ContDiffOn ℝ ∞ u (ball 0 r) ∧ ContDiffOn ℝ ∞ v (ball 0 r) ∧
       PhysicalSheetWeakAreaEquation Y u (ball 0 r) ∧ PhysicalSheetWeakAreaEquation Y v (ball 0 r) ∧
       ∀ w∈ball (0:ℂ) r,u w<v w ∧ |u w|+‖fderiv ℝ u w‖<ε ∧ |v w|+‖fderiv ℝ v w‖<ε) →
    ∀ φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball 0 r →
      0≤∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2

end TwoAxisHelicoid.Paper
