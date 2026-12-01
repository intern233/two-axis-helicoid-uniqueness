import TwoAxisHelicoid.FiniteGaussIntrinsicIntegral
import TwoAxisHelicoid.FiniteGaussMassLower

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

/-- A curvature-normalized finite Gauss chart contains a fixed positive
amount of actual intrinsic curvature, integrated using its canonical
Riemannian volume. No area measure or curvature identity is assumed. -/
theorem actual_finite_gauss_intrinsic_mass_lower
    {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {r B ρ : ℝ}
    (positiveR : 0<r) (positiveB : 0<B) (positiveρ : 0<ρ)
    (small : ρ < min (r/4) (r^2/(128*B)))
    (analytic : AnalyticOnNhd ℂ g (ball (0:ℂ) r))
    (bound : ∀ z∈ball (0:ℂ) r,‖g z‖≤B)
    (derivative : ∀ z∈ball (0:ℂ) r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    (normalization : ∀ v : ℂ,‖fderiv ℝ (euclideanUnitChartNormal X) 0 v‖=
      ‖coordinateToEuclidean (fderiv ℝ X 0 v)‖) :
    let N : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) (r/4),isOpen_ball⟩
    let sub : (N : Set ℂ)⊆ball (0:ℂ) r := ball_subset_ball (by linarith)
    let ag : AnalyticOnNhd ℂ g N := analytic.mono sub
    let dX := fun z hz => derivative z (sub hz)
    let h := actualFiniteGaussMetric N ag dX
    Real.pi*ρ^2/(8*(1+B^2)^2)≤
      (∫ q in (Subtype.val : N → ℂ) ⁻¹' closedBall (0:ℂ) ρ,
        -2*surfaceGaussianCurvature h q
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h) := by
  intro N sub ag dX h
  have transformed := actual_finite_gauss_intrinsic_integral N
    (by positivity : (0:ℝ)<r/4) (fun _ hz => hz)
    (analytic.mono (ball_subset_ball (by linarith : 3*(r/4)≤r))) ag dX
    isClosed_closedBall.measurableSet
    (closedBall_subset_ball (small.trans_le (min_le_left _ _)))
  rw [transformed]
  exact actual_finite_gauss_jacobi_mass_lower positiveR positiveB positiveρ small
    analytic bound derivative normalization

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actual_finite_gauss_intrinsic_mass_lower
