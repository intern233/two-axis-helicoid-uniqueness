import TwoAxisHelicoid.GaussianCurvatureNaturality
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Naturality.Pullback.LocalCross

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The intrinsic Gaussian curvature is preserved pointwise by an arbitrary
smooth local diffeomorphism equipped with the actual pullback metric. -/
theorem local_pullback_gaussian_curvature {M N:Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [IsManifold 𝓘(ℝ,ℂ) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) N) {F:M→N} (L:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F) (p:M) :
    surfaceGaussianCurvature (localPullMetric g F L) p=surfaceGaussianCurvature g (F p) := by
  let k:=localPullMetric g F L
  let frame:=normalFrame k p
  have inn (a b:ℂ) : g.inner (F p) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F p (frame a))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F p (frame b))=inner ℝ a b :=
    (localPullMetric_inner g F L p (frame a) (frame b)).symm.trans (normalFrame_inner k p a b)
  change metricRm04StandardAt k p (frame 1) (frame I) (frame I) (frame 1)=_
  rw [metricRm04StandardAt_localPullMetric g F L,surface_curvature_pair,inn,inn,inn,complex_inner_gram_determinant]
  simp

end TwoAxisHelicoid.Paper
