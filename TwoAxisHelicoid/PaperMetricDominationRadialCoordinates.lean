import TwoAxisHelicoid.PaperRegularPlaqueRadialCompleteness
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Comparison.DistanceScaling

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Enlarging a Riemannian metric preserves nonexpansion of a map out of the surface. -/
theorem intrinsic_lipschitz_one_of_larger_metric {M V:Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M] [PseudoEMetricSpace V]
    (g k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (le:∀ p v,g.inner p v v≤k.inner p v v)
    (F:M→V) (h:letI:=intrinsicSurfaceMetric g;LipschitzWith 1 F):
    letI:=intrinsicSurfaceMetric k;LipschitzWith 1 F := by
  have b(p q:M):edist (F p) (F q)≤riemannianEDistOf g p q:=by
    let _ := intrinsicSurfaceMetric g
    simpa only [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] using h p q
  let _ := intrinsicSurfaceMetric k
  intro p q
  simpa only [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist] using
    (b p q).trans (edistOf_mono g k le p q)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsic_lipschitz_one_of_larger_metric
