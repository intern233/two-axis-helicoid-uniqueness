import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Distance.Finiteness
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Comparison.DistanceScaling
import TwoAxisHelicoid.ConnectedEMetric
import TwoAxisHelicoid.MetricCurvaturePointPicking

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Metric Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [PreconnectedSpace M]

/-- The ordinary distance supplied by the actual smooth metric on a
connected surface, with its original topology. -/
@[instance_reducible] def intrinsicSurfaceMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) : MetricSpace M := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ℂ M
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ℂ (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x v w; rfl⟩⟩
  let : EMetricSpace M := .ofRiemannianMetric 𝓘(ℝ,ℂ) M
  exact EMetricSpace.toMetricSpace TwoAxisHelicoid.edist_ne_top_of_preconnected

theorem intrinsicSurfaceMetric_edist
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p q : M) :
    let := intrinsicSurfaceMetric g
    edist p q=riemannianEDistOf g p q := by
  let := intrinsicSurfaceMetric g
  rfl

theorem intrinsicSurfaceMetric_closedBall
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ} (nonnegative : 0≤R) :
    let := intrinsicSurfaceMetric g
    closedBall p R={q | riemannianEDistOf g p q≤ENNReal.ofReal R} := by
  let := intrinsicSurfaceMetric g
  ext q
  rw [mem_closedBall,←ENNReal.ofReal_le_ofReal_iff nonnegative,←edist_dist,
    intrinsicSurfaceMetric_edist]
  change riemannianEDistOf g q p≤_ ↔ riemannianEDistOf g p q≤_
  rw [riemannianEDistOf_comm]

theorem intrinsic_surface_closed_ball_isClosed
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {R : ℝ} (nonnegative : 0≤R) :
    IsClosed {q | riemannianEDistOf g p q≤ENNReal.ofReal R} := by
  let := intrinsicSurfaceMetric g
  rw [←intrinsicSurfaceMetric_closedBall g p nonnegative]
  exact isClosed_closedBall

/-- Point selection for the actual intrinsic distance, without a caller
supplied metric or distance-compatibility premise. -/
theorem intrinsic_surface_point_selection
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {q : M} {R : ℝ} {f : M → ℝ}
    (positiveR : 0<R)
    (compact : IsCompact {p | riemannianEDistOf g q p≤ENNReal.ofReal (2*R)})
    (continuous : Continuous f) (positive : 0<f q) :
    ∃ (p : M) (r : ℝ), 0<r ∧ r≤R ∧
      {y | riemannianEDistOf g p y≤ENNReal.ofReal r} ⊆
        {y | riemannianEDistOf g q y≤ENNReal.ofReal (2*R)} ∧
      R*f q≤r*f p ∧ 0<f p ∧
      ∀ y,riemannianEDistOf g p y≤ENNReal.ofReal r → f y≤2*f p := by
  let := intrinsicSurfaceMetric g
  have oldCompact : IsCompact (closedBall q (2*R)) := by
    rw [intrinsicSurfaceMetric_closedBall g q (by positivity)]
    exact compact
  obtain ⟨p,r,rp,rR,inside,lower,fp,upper⟩ :=
    compact_ball_linear_point_selection positiveR oldCompact continuous.continuousOn positive
  rw [intrinsicSurfaceMetric_closedBall g p rp.le,
    intrinsicSurfaceMetric_closedBall g q (by positivity)] at inside
  rw [intrinsicSurfaceMetric_closedBall g p rp.le] at upper
  exact ⟨p,r,rp,rR,inside,lower,fp,upper⟩

omit [T2Space M] [PreconnectedSpace M] in
/-- A ball for a positively dilated actual metric is contained in the
unscaled ball whenever their radii have the corresponding order. -/
theorem scaled_intrinsic_surface_ball_subset
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {a r R : ℝ}
    (positive : 0<a) (radius : R≤a*r) :
    {q | riemannianEDistOf (scaleMetric (a^2) (sq_pos_of_pos positive) g) p q≤ENNReal.ofReal R} ⊆
      {q | riemannianEDistOf g p q≤ENNReal.ofReal r} := by
  intro q hq
  have scaled := hq.trans (ENNReal.ofReal_le_ofReal radius)
  rw [edistOf_scale,Real.sqrt_sq positive.le,ENNReal.ofReal_mul positive.le] at scaled
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr positive).ne'
    ENNReal.ofReal_ne_top).mp scaled

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsic_surface_point_selection
#print axioms TwoAxisHelicoid.scaled_intrinsic_surface_ball_subset
