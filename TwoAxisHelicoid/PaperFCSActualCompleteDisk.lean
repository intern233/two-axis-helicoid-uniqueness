import TwoAxisHelicoid.PaperFCSActualConformalDistance
import TwoAxisHelicoid.PaperFCSNoCompleteDisk

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Filter MeasureTheory Topology Metric Manifold Bundle Laplacian
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold NNReal ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Every complete metric conformal to the unit disk has a negative
smooth compact test for minus its Laplacian plus Gaussian curvature,
expressed in the actual conformal disk coordinate. The reciprocal
length density need only be real analytic on the open disk. -/
theorem fcs_negative_test_of_complete_disk_chart {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    [SigmaCompactSpace M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (complete : RiemannianMetricComplete g)
    (c : OpenPartialHomeomorph M ℂ) (src : c.source=univ) (tar : c.target=ball (0:ℂ) 1)
    (smooth : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) 1 c.symm c.target)
    {h : ℂ→ℝ} (regular : ∀ z∈c.target, AnalyticAt ℝ h z ∧ 0<h z)
    (metric : ∀ z∈c.target, ∀ v : ℂ, Real.sqrt (g.inner (c.symm z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c.symm z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) c.symm z v))=(h z)⁻¹*‖v‖) :
    ∃ f : ℂ→ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f⊆c.target ∧
      (∫ z, planeGradientSq f z+(Δ (fun w=>Real.log (h w))) z*(f z)^2)<0 := by
  obtain ⟨proper,lens⟩ := fcs_actual_complete_disk_distance g complete c src tar smooth (fun z hz => (regular z hz).2) metric
  rw [tar]
  exact fcs_unstable_complete_conformal_disk (fun z hz => regular z (tar ▸ hz)) proper lens

end TwoAxisHelicoid.Paper
