import TwoAxisHelicoid.FiniteExponentialMetricExpansion
import TwoAxisHelicoid.EmbeddedMinimalParametrization
import TwoAxisHelicoid.RadialDiskNormalVariation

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

omit [T2Space M] in
/-- The spatial derivative in finite exponential coordinates has exactly
the genuine exponential pullback metric. -/
theorem finite_exponential_immersion_metric
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (p : M) {z : ℂ} (domain : normalFrame g p z∈expDomain g p) (v w : ℂ) :
    inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ framedExpMap g p) z v))
      (coordinateToEuclidean (fderiv ℝ (Y ∘ framedExpMap g p) z w))=
        hadamardMetricCoefficients g p z v w := by
  have smoothF := contMDiffAt_framedExpMap g p domain
  have smoothX : ContDiffAt ℝ ∞ (Y ∘ framedExpMap g p) z :=
    (smooth.contMDiffAt.comp z smoothF).contDiffAt
  have physical := coordinateToEuclidean.contMDiff.comp smooth
  have chain := mfderiv_comp z (physical.mdifferentiable (by simp) _)
    (smoothF.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at chain
  have derivative := (coordinateToEuclidean.hasFDerivAt.comp z
    (smoothX.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ framedExpMap g p)) z=_ at chain
  rw [derivative] at chain
  have first := congrArg (fun L : ℂ →L[ℝ] SurfaceEuclideanSpace => L v) chain
  have second := congrArg (fun L : ℂ →L[ℝ] SurfaceEuclideanSpace => L w) chain
  simp only [ContinuousLinearMap.comp_apply] at first second
  rw [first,second]
  exact isometric _ _ _

/-- A finite exponential parametrization of the actual immersed surface
has a uniform lower spatial derivative bound. -/
theorem finite_exponential_immersion_speed_lower
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (p : M) {R : ℝ} (positiveR : 0<R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    {z : ℂ} (inside : z∈ball (0:ℂ) R) (v : ℂ) :
    ‖v‖≤‖coordinateToEuclidean (fderiv ℝ (Y ∘ framedExpMap g p) z v)‖ := by
  have lower := finite_exponential_metric_dominates_euclidean g p positiveR domain nonpositive inside v
  rw [←finite_exponential_immersion_metric g smooth isometric p
    (domain _ (ball_subset_ball (by linarith : R≤3*R) inside)) v v,
    real_inner_self_eq_norm_sq] at lower
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp lower

omit [T2Space M] in
/-- The radial spatial speed of the actual normal exponential is exact. -/
theorem finite_exponential_immersion_radial_speed
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (p : M) {z : ℂ} {t : ℝ} (domain : normalFrame g p (t • z)∈expDomain g p) :
    ‖coordinateToEuclidean (fderiv ℝ (Y ∘ framedExpMap g p) (t • z) z)‖=‖z‖ := by
  have normSquare := finite_exponential_immersion_metric g smooth isometric p domain z z
  rw [real_inner_self_eq_norm_sq] at normSquare
  have radial : hadamardMetricCoefficients g p (t • z) z z=‖z‖^2 := by
    by_cases zero : t=0
    · rw [zero,zero_smul,hadamard_metric_at_origin,real_inner_self_eq_norm_sq]
    · have gauss := gauss_lemma_framedExpMap g p z domain
      change hadamardMetricCoefficients g p (t • z) (t • z) z=inner ℝ (t • z) z at gauss
      simp only [map_smul,_root_.smul_apply,smul_eq_mul,real_inner_smul_left,
        real_inner_self_eq_norm_sq] at gauss
      exact mul_left_cancel₀ zero gauss
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (normSquare.trans radial)

/-- The finite exponential gives genuine smooth minimal immersion data
in Euclidean coordinates, derived from the original embedded surface. -/
theorem finite_exponential_immersion_coordinate_data
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (embedded : IsEmbedding Y) (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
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
  refine ⟨smoothX,?_,embedded_minimal_surface_parameter embedded regular minimal smoothX⟩
  rw [injective_iff_map_eq_zero]
  intro v zero
  have lower := finite_exponential_immersion_speed_lower g smooth isometric p positiveR domain nonpositive inside v
  rw [zero,map_zero,norm_zero] at lower
  exact norm_le_zero_iff.mp lower

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_immersion_speed_lower
