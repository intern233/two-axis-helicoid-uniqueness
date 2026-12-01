import TwoAxisHelicoid.OnePointRealCircle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid

theorem onePointReal_pathConnectedSpace : PathConnectedSpace (OnePoint ℝ) := by
  let : PathConnectedSpace (Metric.sphere (0 : ℂ) 1) := inferInstanceAs (PathConnectedSpace Circle)
  exact onePointRealComplexCircle.symm.pathConnectedSpace

theorem onePointReal_locallyPathConnectedSpace : LocallyPathConnectedSpace (OnePoint ℝ) := by
  let : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  let : LocallyPathConnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    inferInstanceAs (LocallyPathConnectedSpace Circle)
  exact onePointRealComplexCircle.symm.locallyPathConnectedSpace

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.onePointReal_pathConnectedSpace
#print axioms TwoAxisHelicoid.onePointReal_locallyPathConnectedSpace
