import TwoAxisHelicoid.FiniteLocalExponentialStability
import TwoAxisHelicoid.PlanarOpenMetricIntegral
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

/-- In the actual plane, coefficient curvature agrees with intrinsic curvature. -/
theorem planar_gaussian_curvature_coefficients
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) (z : ℂ) :
    coefficientSectional (planarMetricCoefficients g) z 1 I=surfaceGaussianCurvature g z := by
  have localId : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (id : ℂ → ℂ) z :=
    ⟨(Diffeomorph.refl 𝓘(ℝ,ℂ) ℂ ∞).toPartialDiffeomorph,mem_univ _,fun _ _ => rfl⟩
  have same : pullbackMetricCoefficients g (id : ℂ → ℂ)=planarMetricCoefficients g := by
    ext q v w
    simp only [pullbackMetricCoefficients,planarMetricCoefficients,mfderiv_id,id_eq]
    rfl
  simpa only [same,id_eq] using local_diffeomorph_gaussian_curvature g localId

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- Any actual smooth extension of the finite normal metric has the
stable mass bound on every measurable central parameter patch. This
does not require that the exponential be injective on the surface. -/
theorem finite_exponential_metric_patch_mass
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D)
    (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (same : ∀ z∈ball (0:ℂ) 1,planarMetricCoefficients h z=hadamardMetricCoefficients g p z)
    {A : Set ℂ} (measurableA : MeasurableSet A) (inside : A⊆closedBall (0:ℂ) (1/4)) :
    (∫ z in A,-2*surfaceGaussianCurvature h z
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := ℂ) h)≤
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
  have central : (∫ z in A,W z)≤∫ z : ℂ,W z*(smoothRadialBump (1/4) z)^2 := by
    apply central_mass_le_weighted (by norm_num) _ nonnegativeW measurableA inside
    convert (continuousK.const_mul (-2)).mul continuousArea using 1
    norm_num
  have transformed : (∫ z in A,-2*surfaceGaussianCurvature h z
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := ℂ) h)=∫ z in A,W z := by
    rw [planar_riemannian_setIntegral h _ measurableA]
    apply setIntegral_congr_fun measurableA
    intro z hz
    change metricCartesianAreaDensity (planarMetricCoefficients h) z*(-2*surfaceGaussianCurvature h z)=W z
    have innerPoint : z∈ball (0:ℂ) 1 := closedBall_subset_ball (by norm_num : (1:ℝ)/4<1) (inside hz)
    have germ : planarMetricCoefficients h=ᶠ[𝓝 z] b := by
      filter_upwards [isOpen_ball.mem_nhds innerPoint] with w hw
      exact same w hw
    rw [←planar_gaussian_curvature_coefficients h z,coefficientSectional_germ germ 1 I]
    have density : metricCartesianAreaDensity (planarMetricCoefficients h) z=metricCartesianAreaDensity b z := by
      simp only [metricCartesianAreaDensity,same z innerPoint]
      rfl
    rw [density]
    dsimp only [W]
    ring
  rw [transformed]
  exact central.trans (finite_intrinsic_stable_mass_without_injectivity g p positiveN domain
    nonpositive stable nonnegativeD bound)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_metric_patch_mass
