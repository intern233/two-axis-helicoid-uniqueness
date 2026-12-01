import TwoAxisHelicoid.FiniteImmersedGaussChart

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Bundle Manifold Filter Metric Topology
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- An actual curvature-controlled immersion produces a uniform Gauss chart.
No curvature normalization, global embedding or normal field is needed.
The chart lives in the exponential parameter plane: no injectivity of
the exponential on the original surface is needed. -/
theorem finite_immersed_gauss_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M)
    (domain : ∀ z∈ball (0:ℂ) (3*(1/32)),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (curvature : ∀ z∈ball (0:ℂ) (1/32),surfaceCurvatureScale Y (framedExpMap g p z)≤2) :
    let X := Y ∘ framedExpMap g p
    ∃ (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞) (G : ℂ → ℂ),
      Φ 0=0 ∧ Φ.source=ball 0 (1/4096) ∧ AnalyticOnNhd ℂ G (ball 0 (1/4096)) ∧
      (∀ w∈ball 0 (1/4096),Φ w∈ball 0 (1/64) ∧ ‖G w‖≤6 ∧
        HasFDerivAt (X ∘ Φ) (nullRealDerivative (finiteGaussTriple (G w) 1)) w) := by
  intro X
  have data (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) :=
    finite_exponential_immersed_coordinate_data g smooth isometric regular minimal p
      (by norm_num : (0:ℝ)<1/32) domain nonpositive hz
  have normalBound (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) (v : ℂ) :
      ‖fderiv ℝ (euclideanUnitChartNormal X) z v‖≤2*‖coordinateToEuclidean (fderiv ℝ X z v)‖ := by
    have exactNorm := continuous_minimal_parameter_chart_curvature regular minimal
      (s := framedExpMap g p) (u := z)
      (contMDiffAt_framedExpMap g p
        (domain _ (ball_subset_ball (by norm_num : (1:ℝ)/32≤3*(1/32)) hz))).continuousAt (by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact ⟨(data w hw).1,(data w hw).2.1⟩) v
    exact exactNorm.trans_le (mul_le_mul_of_nonneg_right (curvature z hz) (norm_nonneg _))
  have radialSpeed (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖coordinateToEuclidean (fderiv ℝ X (t • z) z)‖≤‖z‖ :=
    (finite_exponential_immersion_radial_speed g smooth isometric p
      (domain _ (ball_subset_ball (by norm_num : (1:ℝ)/32≤3*(1/32))
        (smul_mem_centered_ball_of_mem_unit_interval hz ht)))).le
  have lower (z : ℂ) (hz : z∈ball (0:ℂ) (1/32)) (v : ℂ) :
      ‖v‖≤‖coordinateToEuclidean (fderiv ℝ X z v)‖ :=
    finite_exponential_immersion_speed_lower g smooth isometric p (by norm_num) domain nonpositive hz v
  exact radial_minimal_disk_developed_chart data normalBound radialSpeed lower

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_immersed_gauss_chart
