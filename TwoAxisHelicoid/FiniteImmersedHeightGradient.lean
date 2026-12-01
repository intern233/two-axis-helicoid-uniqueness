import TwoAxisHelicoid.FiniteImmersedLocalChart
import TwoAxisHelicoid.LocalParameterTangentRange
import TwoAxisHelicoid.FiniteGaussPositiveHeight
import TwoAxisHelicoid.FiniteExponentialDistance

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

/-- Positive height controls every original tangent direction of an
actual curvature-controlled immersed disk. The Gauss chart and its
tangent identification are constructed, without a spatial embedding. -/
theorem finite_immersed_positive_height_gradient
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
    (curvature : ∀ z∈ball (0:ℂ) (1/32),surfaceCurvatureScale Y (framedExpMap g p z)≤2)
    (V : SurfaceEuclideanSpace) (h : ℝ)
    (side : ∀ z∈ball (0:ℂ) (1/32),
      0 < inner ℝ V (coordinateToEuclidean (Y (framedExpMap g p z)-Y p))+h)
    (v : TangentSpace 𝓘(ℝ,ℂ) p) :
    |inner ℝ V (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)|≤
      (32768*h)*@norm SurfaceEuclideanSpace inferInstance
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v) := by
  obtain ⟨Φ,G,center,source,analytic,representation⟩ :=
    finite_immersed_gauss_chart g smooth isometric regular minimal p domain nonpositive curvature
  let s := framedExpMap g p ∘ (Φ : ℂ → ℂ)
  let F := fun z => Y (s z)-Y p
  have start : s 0=p := by
    simp only [s,Function.comp_apply,center,framedExpMap_apply,map_zero,expMap_zero]
  have derivative (z : ℂ) (hz : z∈ball (0:ℂ) (1/4096)) :
      HasFDerivAt F (nullRealDerivative (finiteGaussTriple (G z) 1)) z :=
    ((representation z hz).2.2).sub_const (Y p)
  have sourceZero : (0:ℂ)∈Φ.source := by rw [source]; simp
  have localExp := (finite_exponential_metric_data g p isOpen_ball domain nonpositive).2.2.2.2
  have localS : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ s 0 :=
    (Φ.isLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ sourceZero).comp 𝓘(ℝ,ℂ) M (localExp ⟨Φ 0,by rw [center]; simp⟩)
  obtain ⟨w,hw⟩ := local_parameter_spans_tangent
    (coordinateToEuclidean.contMDiff.comp smooth) localS (v:ℂ)
  have identified : coordinateToEuclidean (fderiv ℝ F 0 w)=
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v := by
    have dY : HasFDerivAt (Y ∘ s) (nullRealDerivative (finiteGaussTriple (G 0) 1)) 0 :=
      (representation 0 (by simp)).2.2
    have df := (dY.sub_const (Y p)).fderiv
    have actual := (coordinateToEuclidean.hasFDerivAt.comp 0 dY).fderiv
    change fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ s)) 0 w=_ at hw
    rw [actual] at hw
    change fderiv ℝ F 0=nullRealDerivative (finiteGaussTriple (G 0) 1) at df
    change coordinateToEuclidean (fderiv ℝ F 0 w)=
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p :
        ℂ →L[ℝ] SurfaceEuclideanSpace) (v:ℂ)
    rw [df]
    change coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G 0) 1) w)=
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (s 0) :
        ℂ →L[ℝ] SurfaceEuclideanSpace) (v:ℂ) at hw
    rw [start] at hw
    exact hw
  have bound := finite_gauss_positive_height_tangent_bound
    (by norm_num : (0:ℝ)<1/4096) (by simp [F,start]) analytic derivative V (h := h) (by
      intro z hz
      exact side (Φ z) (ball_subset_ball (by norm_num : (1:ℝ)/64≤1/32) ((representation z hz).1))) w
  rw [identified] at bound
  have factor : 8*h/((1:ℝ)/4096)=32768*h := by ring
  rw [factor] at bound
  exact bound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_immersed_positive_height_gradient
