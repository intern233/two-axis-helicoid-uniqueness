import TwoAxisHelicoid.EuclideanChartNormalEnergy
import TwoAxisHelicoid.EuclideanMorreyCoordinateData
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Variation.ParamStabilityMorreyWS

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Bundle Manifold InnerProductSpace
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A regular harmonic conformal Euclidean chart has zero trace of
the actual intrinsic second fundamental form. -/
theorem euclidean_harmonic_chart_zero_mean
    (N : TopologicalSpace.Opens ℂ) (U : ℂ → EuclideanSpace ℝ (Fin 3))
    (smooth : ContDiffOn ℝ ∞ U N)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ U z))
    (conformal : ∀ z∈N,DiskMapConformalAt euclideanMetric U z)
    (harmonic : HarmonicOnNhd U N) (q : N) :
    let g := euclideanChartMetric N U smooth regular
    secondFundamentalFormAmbientAt g euclideanMetric (fun p : N => U p) q
        (normalFrame g q 1) (normalFrame g q 1)+
      secondFundamentalFormAmbientAt g euclideanMetric (fun p : N => U p) q
        (normalFrame g q I) (normalFrame g q I)=0 := by
  intro g
  have metric (z : N) (v w : ℂ) : euclideanMetric.inner (U z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) U z v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) U z w)=g.inner z v w := by
    rw [mfderiv_eq_fderiv]
    exact (euclideanChartMetric_inner N U smooth regular z v w).symm
  have tension : diskMapTension euclideanMetric U q=0 :=
    (euclidean_disk_tension_eq_laplacian (harmonic q q.property).1).trans
      (harmonic q q.property).2.eq_of_nhds
  have mean := sum_secondFundamentalForm_orthonormal_eq_zero_WS N g euclideanMetric U
    (euclidean_chart_restriction_smooth N U smooth) metric q
    (conformal q q.property) tension
    (surfaceMetricOrthonormalBasis g q) (surfaceMetricOrthonormalBasis_inner g q)
  simpa only [Fin.sum_univ_two,surfaceMetricOrthonormalBasis_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using mean

/-- The intrinsic Jacobi potential of that actual harmonic chart is
minus twice its Gaussian curvature. -/
theorem euclidean_harmonic_chart_secondForm_potential
    (N : TopologicalSpace.Opens ℂ) (U : ℂ → EuclideanSpace ℝ (Fin 3))
    (smooth : ContDiffOn ℝ ∞ U N)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ U z))
    (conformal : ∀ z∈N,DiskMapConformalAt euclideanMetric U z)
    (harmonic : HarmonicOnNhd U N) (q : N) :
    let g := euclideanChartMetric N U smooth regular
    euclideanSecondFormNormSq g (fun p : N => U p) q=-2*surfaceGaussianCurvature g q := by
  intro g
  exact euclidean_minimal_secondForm_potential g
    (euclidean_chart_restriction_smooth N U smooth) (fun _ _ _ => rfl) q
    (euclidean_harmonic_chart_zero_mean N U smooth regular conformal harmonic q)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_harmonic_chart_secondForm_potential
