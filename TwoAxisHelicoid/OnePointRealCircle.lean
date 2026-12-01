import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric

/-- The actual complex unit circle parametrizes the one-point
compactification of a complete real axis. -/
def onePointRealComplexCircle : OnePoint ℝ ≃ₜ sphere (0 : ℂ) 1 := by
  let Q := Complex.orthonormalBasisOneI.repr
  let E : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (Q.toHomeomorph.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (by simp))
  exact (onePointEquivSphereOfFinrankEq (by simp)).trans E.symm

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.onePointRealComplexCircle
