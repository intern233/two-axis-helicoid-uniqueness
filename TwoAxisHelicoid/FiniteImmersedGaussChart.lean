import TwoAxisHelicoid.FiniteExponentialImmersionMetric
import TwoAxisHelicoid.RadialMinimalDevelopedChart
import TwoAxisHelicoid.ImmersedMinimalParametrization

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

/-- The finite exponential gives genuine smooth minimal immersion data
in Euclidean coordinates, derived from the original immersed surface. -/
theorem finite_exponential_immersed_coordinate_data
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) {R : ℝ} (positiveR : 0<R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {z : ℂ} (inside : z∈ball (0:ℂ) R) :
    ContDiffAt ℝ ∞ (Y ∘ framedExpMap g p) z ∧
      Injective (fderiv ℝ (Y ∘ framedExpMap g p) z) ∧
      coordinateMeanCurvature (Y ∘ framedExpMap g p) z=0 := by
  have smoothX : ContDiffAt ℝ ∞ (Y ∘ framedExpMap g p) z :=
    (smooth.contMDiffAt.comp z (contMDiffAt_framedExpMap g p
      (domain _ (ball_subset_ball (by linarith : R≤3*R) inside)))).contDiffAt
  refine ⟨smoothX,?_,continuous_minimal_surface_parameter regular minimal
    (contMDiffAt_framedExpMap g p
      (domain _ (ball_subset_ball (by linarith : R≤3*R) inside))).continuousAt smoothX⟩
  rw [injective_iff_map_eq_zero]
  intro v zero
  have lower := finite_exponential_immersion_speed_lower g smooth isometric p positiveR domain nonpositive inside v
  rw [zero,map_zero,norm_zero] at lower
  exact norm_le_zero_iff.mp lower

/-- The actual normalized surface, through its finite exponential map,
produces a uniform finite Gauss chart with center curvature exactly one.
The chart lives in the exponential parameter plane: no injectivity of
the exponential on the original surface is needed. -/
theorem finite_normalized_immersed_gauss_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) (one : surfaceCurvatureScale Y p=1)
    (domain : ∀ z∈ball (0:ℂ) (3*(1/32)),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (curvature : ∀ z∈ball (0:ℂ) (1/32),surfaceCurvatureScale Y (framedExpMap g p z)≤2) :
    let X := Y ∘ framedExpMap g p
    ∃ (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞) (G : ℂ → ℂ),
      Φ 0=0 ∧ Φ.source=ball 0 (1/4096) ∧ AnalyticOnNhd ℂ G (ball 0 (1/4096)) ∧
      (∀ w∈ball 0 (1/4096),Φ w∈ball 0 (1/64) ∧ ‖G w‖≤6 ∧
        HasFDerivAt (X ∘ Φ) (nullRealDerivative (finiteGaussTriple (G w) 1)) w) ∧
      ∀ v : ℂ,‖fderiv ℝ (euclideanUnitChartNormal (X ∘ Φ)) 0 v‖=
        ‖coordinateToEuclidean (fderiv ℝ (X ∘ Φ) 0 v)‖ := by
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
  obtain ⟨Φ,G,center,source,analytic,representation⟩ :=
    radial_minimal_disk_developed_chart data normalBound radialSpeed lower
  refine ⟨Φ,G,center,source,analytic,representation,?_⟩
  have primitive := actual_finite_gauss_primitive_regular isOpen_ball analytic
    (fun z hz => (representation z hz).2.2)
  intro v
  have cΦ : ContinuousAt (Φ : ℂ → ℂ) 0 :=
    Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds (by rw [source]; simp))
  have cF : ContinuousAt (framedExpMap g p) (Φ 0) := by
    rw [center]
    exact (contMDiffAt_framedExpMap g p (domain 0 (by norm_num))).continuousAt
  have exactNorm := continuous_minimal_parameter_chart_curvature regular minimal
    (s := framedExpMap g p ∘ (Φ : ℂ → ℂ)) (u := 0) (cF.comp cΦ) (by
      filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/4096)] with z hz
      exact ⟨(primitive.1 z hz).contDiffAt,(primitive.2.2 z hz).1⟩) v
  have start : (framedExpMap g p ∘ (Φ : ℂ → ℂ)) 0=p := by
    rw [Function.comp_apply,center,framedExpMap_apply,map_zero,expMap_zero]
  rw [start,one,one_mul] at exactNorm
  exact exactNorm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_normalized_immersed_gauss_chart
