import TwoAxisHelicoid.FiniteGaussIntrinsicDensity
import TwoAxisHelicoid.FiniteGaussMetricExtension
import TwoAxisHelicoid.PlanarOpenMetricIntegral

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Bundle Manifold Metric MeasureTheory
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N : TopologicalSpace.Opens ℂ) : MeasurableSpace N := borel N
private local instance (N : TopologicalSpace.Opens ℂ) : BorelSpace N := ⟨rfl⟩
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by
  let : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
  infer_instance

/-- The Jacobi density integral in a finite Gauss chart equals the
actual Gaussian curvature integral for its canonical induced volume.
The positive metric extension and measure transport are both proved. -/
theorem actual_finite_gauss_intrinsic_integral
    (N : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    {R : ℝ} (positiveR : 0<R) (withinN : (N : Set ℂ)⊆ball (0:ℂ) R)
    (analyticLarge : AnalyticOnNhd ℂ g (ball (0:ℂ) (3*R)))
    (analytic : AnalyticOnNhd ℂ g N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    {A : Set ℂ} (measurableA : MeasurableSet A) (inside : A⊆N) :
    (∫ q in (Subtype.val : N → ℂ) ⁻¹' A,
      -2*surfaceGaussianCurvature (actualFiniteGaussMetric N analytic derivative) q
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) (actualFiniteGaussMetric N analytic derivative))=
      ∫ z in A,jacobiPotentialDensity X z := by
  let h := actualFiniteGaussMetric N analytic derivative
  let V := fun z : ℂ => 32*‖deriv g z‖^2/(1+normSq (g z))^4
  have potential (q : N) : -2*surfaceGaussianCurvature h q=V q :=
    (actualFiniteGaussMetric_secondForm_potential N analytic derivative q).symm.trans
      (actualFiniteGaussMetric_secondForm_formula N analytic derivative q)
  obtain ⟨extension,sameExtension⟩ := exists_finite_gauss_metric_extension positiveR analyticLarge
  have same (q : N) (v w : ℂ) : h.inner q v w=extension.inner (q:ℂ) v w :=
    (actualFiniteGaussMetric_inner N analytic derivative q v w).trans
      (sameExtension q (withinN q.property) v w).symm
  have area (z : ℂ) (hz : z∈N) :
      metricCartesianAreaDensity (planarMetricCoefficients extension) z=((1+normSq (g z))/2)^2 := by
    have coefficients : planarMetricCoefficients extension z=finiteGaussMetricCoefficients g z := by
      ext v w
      exact sameExtension z (withinN hz) v w
    have pointwise : metricCartesianAreaDensity (planarMetricCoefficients extension) z=
        metricCartesianAreaDensity (finiteGaussMetricCoefficients g) z := by
      exact congrArg (fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ =>
        Real.sqrt (B 1 1*B I I-(B 1 I)^2)) coefficients
    exact pointwise.trans (finiteGaussMetricCoefficients_area g z)
  calc
    _ = ∫ q in (Subtype.val : N → ℂ) ⁻¹' A,V q
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h := by
      apply integral_congr_ae
      filter_upwards with q
      exact potential q
    _ = ∫ z in A,metricCartesianAreaDensity (planarMetricCoefficients extension) z*V z :=
      planar_open_metric_setIntegral N h extension same V measurableA inside
    _ = _ := by
      apply setIntegral_congr_fun measurableA
      intro z hz
      change metricCartesianAreaDensity (planarMetricCoefficients extension) z*V z=jacobiPotentialDensity X z
      rw [area z (inside hz)]
      have density := actualFiniteGaussMetric_curvature_density N analytic derivative
        (⟨z,inside hz⟩ : N)
      rw [potential] at density
      exact (mul_comm _ _).trans density

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actual_finite_gauss_intrinsic_integral
