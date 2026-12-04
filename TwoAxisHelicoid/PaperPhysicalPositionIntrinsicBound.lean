import TwoAxisHelicoid.PaperFilledLeafCauchyAlternatives
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On an arbitrary connected physical piece, the actual Euclidean position
is nonexpanding for the metric induced by the immersion. -/
theorem physical_position_nonexpanding_for_ordinary_metric
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (X:M→E3)
    (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X)
    (metric:∀ p v,g.inner p v v=‖mvfderiv 𝓘(ℝ,ℂ) X p v‖^2) :
    letI:=intrinsicSurfaceMetric g
    LipschitzWith 1 X := by
  let _:=intrinsicSurfaceMetric g
  let _:RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ):M→Type _):=⟨g.toRiemannianMetric⟩
  intro p q
  simp only [ENNReal.coe_one,one_mul,intrinsicSurfaceMetric_edist]
  apply edist_le_riemannianEDist_of_differential_bound (sx.of_le (by simp)) _ p q
  intro y v
  have eq:‖v‖=Real.sqrt (g.inner y v v):=norm_eq_sqrt_real_inner v
  rw [eq,metric,Real.sqrt_sq (norm_nonneg _)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_position_nonexpanding_for_ordinary_metric
