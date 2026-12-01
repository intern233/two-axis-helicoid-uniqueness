import TwoAxisHelicoid.IntrinsicJacobiPartialChart
import TwoAxisHelicoid.PlanarIntrinsicJacobi
import TwoAxisHelicoid.LocalMetricJacobi

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (U : TopologicalSpace.Opens ℂ) : SigmaCompactSpace U := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

/-- A compactly supported global test remains compactly supported on an
open set containing its closed support. -/
theorem compactSupport_restrict_to_containing_open
    (U : TopologicalSpace.Opens ℂ) {f : ℂ → ℝ}
    (compact : HasCompactSupport f) (support : tsupport f⊆U) :
    HasCompactSupport (f ∘ (Subtype.val : U → ℂ)) := by
  have compactPreimage : IsCompact ((Subtype.val : U → ℂ) ⁻¹' tsupport f) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' compact
      (by simpa only [Subtype.range_coe] using support)
  apply HasCompactSupport.of_support_subset_isCompact compactPreimage
  intro x hx
  exact subset_closure hx

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A genuine partial chart inherits the coordinate Jacobi inequality.
An arbitrary global metric extension is used only to identify the
canonical measure; its agreement on the chart is explicitly verified. -/
theorem intrinsic_stability_implies_partial_coordinate_stability
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (V : M → ℝ)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g V f)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {U : TopologicalSpace.Opens ℂ} (within : (U : Set ℂ)⊆Φ.source)
    (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (same : ∀ (x : U) (v w : ℂ),h.inner (x:ℂ) v w=
      g.inner (Φ x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) w))
    {u : ℂ → ℝ} (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (support : tsupport u⊆U) :
    0≤planarMetricJacobiEnergy (planarMetricCoefficients h) (V ∘ Φ) u := by
  have metricEquality : h.restrictOpen U=partialChartMetric g Φ within := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact (same x v w).trans (partialChartMetric_inner g Φ within x v w).symm
  have inequality := intrinsic_jacobi_stability_partialChart g V stable Φ within
    (smooth.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)))
    (compactSupport_restrict_to_containing_open U compact support)
  rw [←metricEquality] at inequality
  rw [planarMetricJacobiEnergy_eq_intrinsic,
    ←intrinsicJacobiEnergy_restrictOpen h U (V ∘ Φ) smooth.contMDiff support]
  exact inequality

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsic_stability_implies_partial_coordinate_stability
