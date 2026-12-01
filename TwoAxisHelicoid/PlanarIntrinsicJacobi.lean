import TwoAxisHelicoid.PlanarRiemannianVolume
import TwoAxisHelicoid.IntrinsicJacobiPullback

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Bundle Manifold MeasureTheory
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The coordinate inverse-metric Jacobi integral equals the canonical
intrinsic one. Both the actual metric gradient and volume are identified. -/
theorem planarMetricJacobiEnergy_eq_intrinsic
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) (V u : ℂ → ℝ) :
    planarMetricJacobiEnergy (planarMetricCoefficients g) V u=intrinsicJacobiEnergy g V u := by
  have gradient (z : ℂ) :
      (∑ i : Fin 2,∑ j : Fin 2,planarMetricEnergyCoefficients (planarMetricCoefficients g) i j z*
        fderiv ℝ u z (![1,I] i)*fderiv ℝ u z (![1,I] j))=
      normGradSqFun g u z*metricCartesianAreaDensity (planarMetricCoefficients g) z := by
    apply planar_metric_energy_gradient_identity (fun z a b => g.symm z a b)
      (fun z v h => g.pos z v h)
    intro v
    have pairing := inner_gradFun g u z v
    rw [mfderiv_eq_fderiv] at pairing
    exact pairing
  unfold intrinsicJacobiEnergy
  rw [planar_riemannian_integral]
  unfold planarMetricJacobiEnergy coordinateQuadraticEnergy
  apply integral_congr_ae
  filter_upwards with z
  rw [gradient]
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planarMetricJacobiEnergy_eq_intrinsic
