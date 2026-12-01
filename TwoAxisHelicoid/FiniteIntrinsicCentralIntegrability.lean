import TwoAxisHelicoid.FiniteIntrinsicCentralMass
import TwoAxisHelicoid.PartialChartIntegrability

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
theorem surface_gaussian_nonpositive
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) (x : M) :
    surfaceGaussianCurvature g x≤0 := by
  unfold surfaceGaussianCurvature
  rw [rm04_eq_inner_riem,g.symm]
  exact nonpositive _ _ _

/-- The curvature potential on the actual central exponential patch
is integrable; its coordinate continuity and the canonical volume's
local finiteness are established inside the proof. -/
theorem finite_intrinsic_central_curvature_integrable
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (domain : ∀ z∈ball (0:ℂ) 3,normalFrame g p z∈expDomain g p)
    (injective : InjOn (framedExpMap g p) (ball (0:ℂ) 3))
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0) :
    IntegrableOn (fun x => -2*surfaceGaussianCurvature g x)
      (framedExpMap g p '' closedBall (0:ℂ) (1/4))
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) := by
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) 3,isOpen_ball⟩
  have data := finite_exponential_metric_data g p isOpen_ball domain nonpositive
  let Φ := injectiveLocalPartialChart U data.2.2.2.2 injective
  have continuousK := finite_exponential_gaussian_continuous g p
    (by norm_num : (0:ℝ)<3/4)
    (fun z hz => domain z (ball_subset_ball (by norm_num : 3*((3:ℝ)/4)≤3) hz)) nonpositive
  have localResult := partialChart_curvature_integrableOn_compact g Φ
    (isCompact_closedBall (0:ℂ) (1/4))
    (by intro z hz; change z∈ball (0:ℂ) 3; exact closedBall_subset_ball (by norm_num : (1:ℝ)/4<3) hz)
    (continuousK.mono (closedBall_subset_ball (by norm_num : (1:ℝ)/4<3/4)))
  exact localResult

/-- Curvature mass of a patch contained in the central normal disk
cannot exceed that of the normal disk. Integrability is proved from
actual local geometry, rather than passed as an assumption. -/
theorem finite_intrinsic_patch_mass_le_central
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (domain : ∀ z∈ball (0:ℂ) 3,normalFrame g p z∈expDomain g p)
    (injective : InjOn (framedExpMap g p) (ball (0:ℂ) 3))
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    {A : Set M} (inside : A ⊆ framedExpMap g p '' closedBall (0:ℂ) (1/4)) :
    (∫ x in A,-2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)≤
      ∫ x in framedExpMap g p '' closedBall (0:ℂ) (1/4),-2*surfaceGaussianCurvature g x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  apply setIntegral_mono_set (finite_intrinsic_central_curvature_integrable g p domain injective nonpositive)
  · exact Filter.Eventually.of_forall (fun x =>
      mul_nonneg_of_nonpos_of_nonpos (by norm_num) (surface_gaussian_nonpositive g nonpositive x))
  · exact Filter.Eventually.of_forall inside

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_intrinsic_patch_mass_le_central
