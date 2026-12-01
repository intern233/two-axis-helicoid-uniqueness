import TwoAxisHelicoid.FiniteGaussIntrinsicMetric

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

theorem actual_finite_gauss_normal_data
    (N : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    (analytic : AnalyticOnNhd ℂ g N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z) :
    ContDiffOn ℝ ∞ (euclideanUnitChartNormal X) N ∧
    (∀ z∈N,inner ℝ (euclideanUnitChartNormal X z) (euclideanUnitChartNormal X z)=1) ∧
    ∀ z∈N,∀ v : ℂ,inner ℝ (euclideanUnitChartNormal X z)
      (fderiv ℝ (coordinateToEuclidean ∘ X) z v)=0 := by
  obtain ⟨smooth,_,regular⟩ := actual_finite_gauss_primitive_regular N.isOpen analytic derivative
  have data (z : ℂ) (hz : z∈N) := harmonicChartNormal_data (smooth z hz)
    (actual_finite_gauss_coordinate_conformal derivative hz) (regular z hz).1
  have same (z : ℂ) (hz : z∈N) : euclideanUnitChartNormal X z=
      coordinateToEuclidean (harmonicChartNormal X z) := by
    rw [euclidean_chart_normal_eq_unitCross]
    exact congrArg coordinateToEuclidean (data z hz).2.2.2.2.1.symm
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have germ : euclideanUnitChartNormal X=ᶠ[𝓝 z] coordinateToEuclidean ∘ harmonicChartNormal X :=
      Filter.eventuallyEq_of_mem (N.isOpen.mem_nhds hz) (fun w hw => same w hw)
    have localSmooth : ContDiffAt ℝ ∞ (coordinateToEuclidean ∘ harmonicChartNormal X) z :=
      coordinateToEuclidean.contDiff.contDiffAt.comp z (data z hz).1.contDiffAt
    exact (localSmooth.congr_of_eventuallyEq germ).contDiffWithinAt
  · intro z hz
    rw [real_inner_self_eq_norm_sq,euclideanUnitChartNormal_unit (regular z hz).1,one_pow]
  · intro z hz v
    have du := (coordinateToEuclidean.hasFDerivAt.comp z (smooth z hz).differentiableAt.hasFDerivAt).fderiv
    rw [same z hz,du]
    change inner ℝ (coordinateToEuclidean (harmonicChartNormal X z))
      (coordinateToEuclidean (fderiv ℝ X z v))=0
    rw [coordinate_euclidean_inner,real_linear_complex_expansion (fderiv ℝ X z) v]
    obtain ⟨_,_,_,_,_,_,perp1,perpI⟩ := data z hz
    change harmonicChartNormal X z ⬝ᵥ fderiv ℝ X z 1=0 at perp1
    change harmonicChartNormal X z ⬝ᵥ fderiv ℝ X z I=0 at perpI
    simp only [dotProduct_add,dotProduct_smul,perp1,perpI,smul_zero,add_zero]

/-- Exact squared norm of the intrinsic second fundamental form of an
actual finite Gauss chart, computed through its genuine unit normal. -/
theorem actualFiniteGaussMetric_secondForm_formula
    (N : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    (analytic : AnalyticOnNhd ℂ g N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    (q : N) :
    euclideanSecondFormNormSq (actualFiniteGaussMetric N analytic derivative)
      (fun p : N => coordinateToEuclidean (X p)) q=
      32*‖deriv g q‖^2/(1+normSq (g q))^4 := by
  let h := actualFiniteGaussMetric N analytic derivative
  let b : Fin 2 → ℂ := fun i => surfaceMetricOrthonormalBasis h q i
  have geometric := actual_finite_gauss_euclidean_data N analytic derivative
  have normal := actual_finite_gauss_normal_data N analytic derivative
  have energy := euclidean_chart_normal_energy_secondForm N (coordinateToEuclidean ∘ X)
    (euclideanUnitChartNormal X) geometric.1 normal.1 geometric.2.1 normal.2.1 normal.2.2 q
  change (∑ i : Fin 2,‖fderiv ℝ (euclideanUnitChartNormal X) q (b i)‖^2)=
    euclideanSecondFormNormSq h (fun p : N => coordinateToEuclidean (X p)) q at energy
  have positive : 0<1+normSq (g q) := by linarith [normSq_nonneg (g q)]
  have frameNorm (i : Fin 2) : ((1+normSq (g q))/2)^2*‖b i‖^2=1 := by
    have normalized := surfaceMetricOrthonormalBasis_inner h q i i
    rw [ite_eq_left rfl] at normalized
    exact (actualFiniteGaussMetric_normSq N analytic derivative q (b i)).symm.trans normalized
  have term (i : Fin 2) : ‖fderiv ℝ (euclideanUnitChartNormal X) q (b i)‖^2=
      16*‖deriv g q‖^2/(1+normSq (g q))^4 := by
    rw [actual_finite_gauss_normal_derivative N.isOpen analytic derivative q.property]
    apply (eq_div_iff (pow_ne_zero 4 positive.ne')).mpr
    have square : (1+normSq (g q))^2*‖b i‖^2=4 := by nlinarith only [frameNorm i]
    field_simp [positive.ne']
    nlinarith only [congrArg (fun r : ℝ => 4*‖deriv g q‖^2*r) square]
  rw [←energy]
  simp only [term,Fin.sum_univ_two]
  ring

/-- The Gauss-coordinate Jacobi density equals actual intrinsic
curvature multiplied by the induced area factor. -/
theorem actualFiniteGaussMetric_curvature_density
    (N : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    (analytic : AnalyticOnNhd ℂ g N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    (q : N) :
    (-2*surfaceGaussianCurvature (actualFiniteGaussMetric N analytic derivative) q)*
      ((1+normSq (g q))/2)^2=jacobiPotentialDensity X q := by
  rw [←actualFiniteGaussMetric_secondForm_potential N analytic derivative q,
    actualFiniteGaussMetric_secondForm_formula N analytic derivative q,
    actual_finite_gauss_jacobi_potential N.isOpen analytic derivative q.property]
  have nonzero : 1+normSq (g q)≠0 := ne_of_gt (by linarith [normSq_nonneg (g q)])
  field_simp [nonzero]
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actualFiniteGaussMetric_curvature_density
