/- Local adaptation under Apache-2.0 from qinz1yang/differential-geometry
commit 13c41a632efb8fbf93101c8a20f2a9214ab33240. Imports relocated;
autoImplicit=false explicit. See SOURCE_MAP.json and MODIFICATIONS.md. -/
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.L2.SmoothSections.Defs
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.L2.SmoothSections.PreHilbert
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.L2.SmoothSections.Integrability
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.L2.Pairing.Defs
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Topology.Algebra.GroupCompletion
import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.InnerProductSpace.Completion

set_option autoImplicit false


noncomputable section


open Manifold MeasureTheory Set Filter Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Integral
namespace L2

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev TensorL2
    [T2Space M] [SigmaCompactSpace M]
    (r s : ℕ) (g : SmoothRiemannianMetric I M) : Type _ :=
  UniformSpace.Completion (SmoothCcTensor g r s)

end L2
end Integral
end DifferentialGeometry

end
