import TwoAxisHelicoid.PaperIntrinsicRadialCauchy
import TwoAxisHelicoid.PaperRadialPhysicalTubes
import TwoAxisHelicoid.PaperCauchyRegularPlaque
import TwoAxisHelicoid.PaperIntrinsicRiemannianShortPaths
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Completeness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Manifold Topology
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Regular ambient disks with a uniform spatial boundary gap imply
completeness of the radius-rescaled intrinsic metric. The ambient limit
may belong to another portion of the same nonproper leaf. -/
theorem radial_metric_complete_of_regular_plaque_disks {M:Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] [SigmaCompactSpace M]
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {X:M→E3}
    (sx:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) 1 X) (away:∀ q,X q≠0)
    (speed:∀ (q:M) (v:TangentSpace 𝓘(ℝ,ℂ) q),Real.sqrt (g.inner q v v)=
      ‖mvfderiv 𝓘(ℝ,ℂ) X q v‖/‖X q‖)
    {L:Set E3} (closedL:IsClosed L) (inside:∀ q,X q∈L)
    (charts:∀ z∈L,z≠0 → ∃ η b:ℝ,0<η ∧ 0<b ∧ ∀ p:M,dist (X p) z<η →
      ∃ (r:ℝ) (f:ℂ→M),ContinuousOn f (closedBall 0 r) ∧ IsOpen (f '' ball 0 r) ∧
      p∈f '' ball 0 r ∧ ∀ w:ℂ,dist w 0=r → b≤dist (X (f w)) (X p)) :
    DifferentialGeometry.RiemannianMetricComplete g := by
  let _ := intrinsicSurfaceMetric g
  have complete : CompleteSpace M := by
    apply Metric.complete_of_cauchySeq_tendsto
    intro u cu
    obtain ⟨lr,ld⟩ := intrinsic_radial_coordinates_lipschitz g sx away speed
    obtain ⟨z,nz,conv,tube⟩ := radial_coordinates_control_physical_tubes away lr ld cu
    have member : z∈L := closedL.mem_of_tendsto conv (Eventually.of_forall fun n => inside (u n))
    exact cauchy_converges_in_regular_plaque X cu tube (intrinsicSurfaceMetric_short_paths g) (charts z member nz)
  exact ⟨complete⟩

end TwoAxisHelicoid.Paper
