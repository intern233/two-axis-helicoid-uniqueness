import TwoAxisHelicoid.FiniteImmersedLocalChart

/-!
# The center curvature in a finite Gauss chart

`finite_immersed_gauss_chart_scale` adds to the (normalization-free) chart of
`finite_immersed_gauss_chart` the stretch of the Gauss map at the center:
`‖dN v‖ = surfaceCurvatureScale Y p * ‖dX v‖`. This is the last step of
`finite_normalized_immersed_gauss_chart`, without assuming `surfaceCurvatureScale Y p = 1`.
-/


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

/-- A finite Gauss chart at an arbitrary point under the curvature bound alone, with the
center curvature scale. -/
theorem finite_immersed_gauss_chart_scale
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
        HasFDerivAt (X ∘ Φ) (nullRealDerivative (finiteGaussTriple (G w) 1)) w) ∧
      ∀ v : ℂ,‖fderiv ℝ (euclideanUnitChartNormal (X ∘ Φ)) 0 v‖=
        surfaceCurvatureScale Y p * ‖coordinateToEuclidean (fderiv ℝ (X ∘ Φ) 0 v)‖ := by
  intro X
  obtain ⟨Φ,G,center,source,analytic,representation⟩ :=
    finite_immersed_gauss_chart g smooth isometric regular minimal p domain nonpositive curvature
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
  rw [start] at exactNorm
  exact exactNorm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_immersed_gauss_chart_scale
