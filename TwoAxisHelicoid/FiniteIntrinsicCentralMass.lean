import TwoAxisHelicoid.FiniteIntrinsicExponentialMass
import TwoAxisHelicoid.PartialChartCurvatureIntegral
import TwoAxisHelicoid.LocalWeightedMass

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

/-- Intrinsic stability bounds the actual curvature integral over the
image of the central normal disk. The domain and injectivity conditions
refer to the actual exponential map; no coordinate measure is assumed. -/
theorem finite_intrinsic_central_curvature_mass
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g p z∈expDomain g p)
    (injective : InjOn (framedExpMap g p) (ball (0:ℂ) (3*(4*(4:ℝ)^n))))
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D) :
    (∫ x in framedExpMap g p '' closedBall (0:ℂ) (1/4),-2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)≤
      324*(16*Real.pi/5)*D^2/(n:ℝ) := by
  let b := hadamardMetricCoefficients g p
  let W := fun z : ℂ => (-2*coefficientSectional b z 1 I)*metricCartesianAreaDensity b z
  have power : (1:ℝ)≤(4:ℝ)^n := one_le_pow₀ (by norm_num)
  have smallDomain (z : ℂ) (hz : z∈ball (0:ℂ) 3) : normalFrame g p z∈expDomain g p :=
    domain z (ball_subset_ball (by linarith : 3≤3*(3*(8*(4:ℝ)^n))) hz)
  have data := finite_exponential_metric_data g p isOpen_ball smallDomain nonpositive
  have continuousK := finite_exponential_gaussian_continuous g p
    (by norm_num : (0:ℝ)<3/4)
    (fun z hz => smallDomain z (ball_subset_ball (by norm_num : 3*((3:ℝ)/4)≤3) hz)) nonpositive
  have continuousB : ContinuousOn b (ball (0:ℂ) (3/4)) :=
    data.1.continuousOn.mono (ball_subset_ball (by norm_num))
  have continuousArea : ContinuousOn (metricCartesianAreaDensity b) (ball (0:ℂ) (3/4)) :=
    ((((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const).mul
      ((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const)).sub
      (((continuousB.clm_apply continuousOn_const).clm_apply continuousOn_const).pow 2)).sqrt
  have nonnegativeW (z : ℂ) (hz : z∈ball (0:ℂ) (3*(1/4))) : 0≤W z := by
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (finite_exponential_gaussian_nonpositive g p isOpen_ball smallDomain nonpositive
        (ball_subset_ball (by norm_num : 3*((1:ℝ)/4)≤3) hz))
  have central : (∫ z in closedBall (0:ℂ) (1/4),W z)≤
      ∫ z : ℂ,W z*(smoothRadialBump (1/4) z)^2 := by
    apply central_mass_le_weighted (by norm_num) _ nonnegativeW
      isClosed_closedBall.measurableSet (fun _ h => h)
    convert (continuousK.const_mul (-2)).mul continuousArea using 1
    norm_num
  have estimate := finite_intrinsic_stable_exponential_mass g p positiveN domain injective
    nonpositive stable nonnegativeD bound
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) 3,isOpen_ball⟩
  let Φ := injectiveLocalPartialChart U data.2.2.2.2
    (injective.mono (ball_subset_ball (by linarith : 3≤3*(4*(4:ℝ)^n))))
  have transformed := ball_chart_curvature_density_integral g Φ
    (by norm_num : (0:ℝ)<1) (by intro z hz; change z∈ball (0:ℂ) 3; simpa only [mul_one] using hz)
    isClosed_closedBall.measurableSet (closedBall_subset_ball (by norm_num : (1:ℝ)/4<1))
  change (∫ x in framedExpMap g p '' closedBall (0:ℂ) (1/4),-2*surfaceGaussianCurvature g x
    ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)=
    ∫ z in closedBall (0:ℂ) (1/4),W z at transformed
  rw [transformed]
  exact central.trans estimate

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_intrinsic_central_curvature_mass
