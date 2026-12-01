/- Local adaptation under Apache-2.0 from qinz1yang/differential-geometry
commit 13c41a632efb8fbf93101c8a20f2a9214ab33240. Imports relocated;
autoImplicit=false explicit. See SOURCE_MAP.json and MODIFICATIONS.md. -/
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Convex.Tensor04SectionalNonnegativeCone
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Algebraic.SectionalCone
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Algebraic.TensorMetric
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Metric.Defs

set_option autoImplicit false


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Convex
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem tensor04SectionalEval_metricRm04At
    (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    tensor04SectionalEval (I := I) (M := M)
        (metricRm04At (I := I) (M := M) g x) v w =
      metricRm04StandardAt (I := I) (M := M) g x v w w v := by
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
theorem metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm04At (I := I) (M := M) g x ∈
        tensor04SectionalNonnegativeCone (I := I) (M := M) ↔
      ∀ v w : TangentSpace I x,
        0 ≤ metricRm04StandardAt (I := I) (M := M) g x v w w v := by
  simp

omit [SigmaCompactSpace M] in
theorem metricRm04_mem_tensor04SectionalNonnegativeCone_iff
    (g : SmoothRiemannianMetric I M) :
    (∀ x : M, metricRm04 (I := I) (M := M) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) ↔
      ∀ x : M, ∀ v w : TangentSpace I x,
        0 ≤ metricRm04StandardAt (I := I) (M := M) g x v w w v := by
  simp

omit [SigmaCompactSpace M] in
theorem metricAlgebraicCurvatureTensorAt_mem_algebraicSectionalNonnegativeCone_iff
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x ∈
        algebraicSectionalNonnegativeCone (I := I) (M := M) ↔
      ∀ v w : TangentSpace I x,
        0 ≤ metricRm04StandardAt (I := I) (M := M) g x v w w v := by
  simp

end DifferentialGeometry.Geometry.Curvature
