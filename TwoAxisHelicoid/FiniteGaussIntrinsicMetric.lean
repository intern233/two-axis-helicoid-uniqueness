import TwoAxisHelicoid.EuclideanHarmonicChartCurvature
import TwoAxisHelicoid.FiniteGaussJacobiDensity

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Bundle Manifold InnerProductSpace Matrix Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem actual_finite_gauss_coordinate_conformal
    {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {N : Set ℂ}
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    {z : ℂ} (inside : z∈N) : ConformalCoordinateDerivatives X z := by
  have nonzero : finiteGaussTriple (g z) 1≠0 := by
    intro zero
    have horizontal := finiteGaussTriple_horizontal (g z) 1
    rw [zero] at horizontal
    norm_num [nullHorizontalMinus] at horizontal
  obtain ⟨_,aa,bb,ab⟩ := nullRealDerivative_conformal (finiteGaussTriple_null (g z) 1) nonzero
  apply (conformalCoordinateDerivatives_iff_dot (derivative z inside).differentiableAt).mpr
  constructor
  · simpa only [(derivative z inside).fderiv,dotProduct,pow_two] using aa.trans bb.symm
  · simpa only [(derivative z inside).fderiv,dotProduct] using ab

theorem actual_finite_gauss_euclidean_data
    (N : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    (analytic : AnalyticOnNhd ℂ g N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z) :
    ContDiffOn ℝ ∞ (coordinateToEuclidean ∘ X) N ∧
    (∀ z∈N,Function.Injective (fderiv ℝ (coordinateToEuclidean ∘ X) z)) ∧
    (∀ z∈N,DiskMapConformalAt euclideanMetric (coordinateToEuclidean ∘ X) z) ∧
      HarmonicOnNhd (coordinateToEuclidean ∘ X) N := by
  obtain ⟨smooth,harmonic,regular⟩ := actual_finite_gauss_primitive_regular N.isOpen analytic derivative
  have du (z : ℂ) (hz : z∈N) : fderiv ℝ (coordinateToEuclidean ∘ X) z=
      coordinateToEuclidean.comp (fderiv ℝ X z) :=
    (coordinateToEuclidean.hasFDerivAt.comp z (smooth z hz).differentiableAt.hasFDerivAt).fderiv
  refine ⟨?_,?_,?_,fun z hz => (harmonic z hz).comp_CLM coordinateToEuclidean⟩
  · intro z hz
    exact (coordinateToEuclidean.contDiff.contDiffAt.comp z (smooth z hz).contDiffAt).contDiffWithinAt
  · intro z hz
    rw [du z hz]
    exact surfaceCartesianEquiv.symm.injective.comp (regular z hz).1
  · intro z hz
    have conformal := (conformalCoordinateDerivatives_iff_dot
      (smooth z hz).differentiableAt).mp (actual_finite_gauss_coordinate_conformal derivative hz)
    simp only [DiskMapConformalAt,diskMapPartial,mfderiv_eq_fderiv,
      euclideanMetric_inner,du z hz]
    change inner ℝ (coordinateToEuclidean (fderiv ℝ X z 1))
        (coordinateToEuclidean (fderiv ℝ X z I))=0 ∧
      inner ℝ (coordinateToEuclidean (fderiv ℝ X z 1))
        (coordinateToEuclidean (fderiv ℝ X z 1))=
      inner ℝ (coordinateToEuclidean (fderiv ℝ X z I))
        (coordinateToEuclidean (fderiv ℝ X z I))
    simp only [coordinate_euclidean_inner]
    exact ⟨conformal.2,conformal.1⟩

/-- The actual induced metric of a normalized finite Gauss immersion. -/
def actualFiniteGaussMetric
    (N : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    (analytic : AnalyticOnNhd ℂ g N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z) :
    SmoothRiemannianMetric 𝓘(ℝ,ℂ) N :=
  euclideanChartMetric N (coordinateToEuclidean ∘ X)
    (actual_finite_gauss_euclidean_data N analytic derivative).1
    (actual_finite_gauss_euclidean_data N analytic derivative).2.1

theorem actualFiniteGaussMetric_normSq
    (N : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    (analytic : AnalyticOnNhd ℂ g N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    (q : N) (v : ℂ) :
    (actualFiniteGaussMetric N analytic derivative).inner q v v=
      ((1+normSq (g q))/2)^2*‖v‖^2 := by
  rw [actualFiniteGaussMetric,euclideanChartMetric_inner,real_inner_self_eq_norm_sq]
  have du := (coordinateToEuclidean.hasFDerivAt.comp (q:ℂ) (derivative q q.property)).fderiv
  rw [du,ContinuousLinearMap.comp_apply,finite_gauss_differential_speed,mul_pow]

theorem actualFiniteGaussMetric_secondForm_potential
    (N : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    (analytic : AnalyticOnNhd ℂ g N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    (q : N) :
    euclideanSecondFormNormSq (actualFiniteGaussMetric N analytic derivative)
      (fun p : N => coordinateToEuclidean (X p)) q=
      -2*surfaceGaussianCurvature (actualFiniteGaussMetric N analytic derivative) q := by
  have data := actual_finite_gauss_euclidean_data N analytic derivative
  exact euclidean_harmonic_chart_secondForm_potential N (coordinateToEuclidean ∘ X)
    data.1 data.2.1 data.2.2.1 data.2.2.2 q

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actualFiniteGaussMetric_secondForm_potential
