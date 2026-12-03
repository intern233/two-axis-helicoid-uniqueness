import TwoAxisHelicoid.NormalIntrinsicBallCovering
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Comparison.HopfRinow.Proper

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The exponential of a complete nonpositively curved leaf is an actual
smooth covering from the ordinary topological plane, even for leaves with
nontrivial fundamental group. -/
theorem complete_nonpositive_leaf_plane_cover {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    [SigmaCompactSpace M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (complete : DifferentialGeometry.RiemannianMetricComplete g)
    (p : M) (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) :
    IsCoveringMap (framedExpMap g p) ∧ IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p) := by
  let _ : NeZero (Module.finrank ℝ ℂ) := ⟨ne_of_gt Module.finrank_pos⟩
  have proper (R : ℝ) : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal R} :=
    DifferentialGeometry.RiemannianMetricComplete.closedEBall_isCompact complete p R
  refine ⟨normal_intrinsic_ball_exp_isCoveringMap g p proper nonpositive,?_⟩
  apply isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
  apply (finite_exponential_metric_data g p isOpen_univ _ nonpositive).2.2.2.2
  intro z _
  exact framed_exp_domain_of_compact_distance_ball g p (proper (‖z‖+1))
    (mem_ball_zero_iff.mpr (lt_add_one _))

end TwoAxisHelicoid.Paper
