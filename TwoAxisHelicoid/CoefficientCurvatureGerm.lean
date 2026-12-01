import TwoAxisHelicoid.PlateauOperatorInstances
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Coordinates.MetricJet.CoefficientSectional

set_option autoImplicit false
namespace TwoAxisHelicoid
open Filter
open scoped Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry.Analysis

/-- Coefficient curvature is determined by the actual local metric germ. -/
theorem coefficientSectional_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {b c : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (same : b=ᶠ[𝓝 z] c) (v w : E) :
    coefficientSectional b z v w=coefficientSectional c z v w := by
  have gram : coefficientGram b=ᶠ[𝓝 z] coefficientGram c := by
    filter_upwards [same] with y hy
    simp only [coefficientGram,hy]
  have jets := jet2_congr_of_eventuallyEq gram
  unfold coefficientSectional coefficientRm04
  rw [jets,same.eq_of_nhds]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.coefficientSectional_germ
