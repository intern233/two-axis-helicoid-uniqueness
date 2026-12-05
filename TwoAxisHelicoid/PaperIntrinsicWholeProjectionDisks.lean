import TwoAxisHelicoid.PaperInverseProjectionDiskMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Manifold Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- All pointed inverse disks of a local projection obey the same intrinsic
Lipschitz bound when its differential controls the induced metric everywhere. -/
theorem intrinsic_lipschitz_on_whole_projection_disks
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [PreconnectedSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (F : M → ℂ) (C : ℝ≥0)
    (bound : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F q ∧ ∀ v : TangentSpace 𝓘(ℝ,ℂ) q,
      Real.sqrt (g.inner q v v) ≤ (C:ℝ)*‖mvfderiv 𝓘(ℝ,ℂ) F q v‖)
    (p : M) (r : ℝ) (L : PointedProjectionDisk F p r) :
    letI := intrinsicSurfaceMetric g
    LipschitzOnWith C L.lift (ball (F p) r) := by
  let _ := intrinsicSurfaceMetric g
  have prop (z : ℂ) (hz : z ∈ ball (F p) r) := continuous_right_inverse_of_local_projection F L.lift
    (bound _).1 (L.continuousOn.continuousAt (isOpen_ball.mem_nhds hz))
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) L.right_inv)
  apply intrinsic_lipschitz_on_convex_of_speed g L.lift (convex_ball (F p) r) C
    (fun z hz => (prop z hz).1.of_le (by simp))
  intro z hz v
  have b := (bound _).2 (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) L.lift z v)
  rwa [(prop z hz).2 v] at b
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.intrinsic_lipschitz_on_whole_projection_disks
