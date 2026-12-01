import TwoAxisHelicoid.LocalParametrizationMass
import TwoAxisHelicoid.FiniteLocalExponentialStability
import TwoAxisHelicoid.FiniteIntrinsicCentralIntegrability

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

/-- Every measurable patch covered by the central exponential image
has the quantitative stable curvature-mass bound. Exponential sheets
are counted by an actual fiber sum; no injectivity is assumed. -/
theorem finite_exponential_patch_mass_without_injectivity
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    {D : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D)
    {A : Set M} (measurableA : MeasurableSet A)
    (covered : A ⊆ framedExpMap g p '' closedBall (0:ℂ) (1/4)) :
    (∫ x in A,-2*surfaceGaussianCurvature g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)≤
      324*(16*Real.pi/5)*D^2/(n:ℝ) := by
  let b := hadamardMetricCoefficients g p
  let χ := smoothRadialBump (1/4)
  have power : (1:ℝ)≤(4:ℝ)^n := one_le_pow₀ (by norm_num)
  have smallDomain (z : ℂ) (hz : z∈ball (0:ℂ) 3) : normalFrame g p z∈expDomain g p :=
    domain z (ball_subset_ball (by linarith : 3≤3*(3*(8*(4:ℝ)^n))) hz)
  have localF := (finite_exponential_metric_data g p isOpen_ball smallDomain nonpositive).2.2.2.2
  have continuousV : Continuous (fun x => -2*surfaceGaussianCurvature g x) :=
    continuous_const.mul (surfaceGaussianCurvature_continuous g)
  have nonnegativeV (x : M) : 0≤-2*surfaceGaussianCurvature g x :=
    mul_nonneg_of_nonpos_of_nonpos (by norm_num) (surface_gaussian_nonpositive g nonpositive x)
  have squareCompact : HasCompactSupport (fun z => χ z^2) :=
    (smoothRadialBump_compact (by norm_num : (0:ℝ)<1/4)).comp_left
      (g := fun a : ℝ => a^2) (by norm_num)
  have squareSupport : tsupport (fun z => χ z^2)⊆ball (0:ℂ) 1 := by
    have subset : tsupport (fun z => χ z^2)⊆tsupport χ := by
      apply closure_minimal _ isClosed_closure
      intro z hz
      apply subset_tsupport χ
      intro zero
      simp [zero] at hz
    exact subset.trans ((smoothRadialBump_support (by norm_num : (0:ℝ)<1/4)).trans
      (closedBall_subset_ball (by norm_num : 2*((1:ℝ)/4)<1)))
  have cover (y : M) (hy : y∈A) : ∃ z∈ball (0:ℂ) 1,framedExpMap g p z=y ∧ 1≤χ z^2 := by
    obtain ⟨z,hz,equal⟩ := covered hy
    refine ⟨z,closedBall_subset_ball (by norm_num : (1:ℝ)/4<1) hz,equal,?_⟩
    rw [show χ z=1 from smoothRadialBump_one (by norm_num) (mem_closedBall_zero_iff.mp hz)]
    norm_num
  have mass := local_parametrization_mass_domination g continuousV nonnegativeV
    (by norm_num : (0:ℝ)<1) (by simpa only [mul_one] using localF)
    ((smoothRadialBump_smooth (1/4)).continuous.pow 2) squareCompact (fun z => sq_nonneg (χ z))
    squareSupport measurableA cover
  have agreement : (∫ z : ℂ,(-2*surfaceGaussianCurvature g (framedExpMap g p z))*χ z^2*
      metricCartesianAreaDensity b z)=
      ∫ z : ℂ,(-2*coefficientSectional b z 1 I)*metricCartesianAreaDensity b z*χ z^2 := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases zero : χ z=0
    · simp only [zero,zero_pow (by decide : 2≠0),mul_zero,zero_mul]
    · have inside : z∈ball (0:ℂ) 3 :=
        closedBall_subset_ball (by norm_num : 2*((1:ℝ)/4)<3)
          (smoothRadialBump_support (by norm_num : (0:ℝ)<1/4) (subset_tsupport χ zero))
      have actualCurvature : coefficientSectional b z 1 I=surfaceGaussianCurvature g (framedExpMap g p z) :=
        local_diffeomorph_gaussian_curvature g (localF ⟨z,inside⟩)
      rw [actualCurvature]
      ring
  change (∫ y in A,-2*surfaceGaussianCurvature g y
    ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g)≤
      (∫ z : ℂ,(-2*surfaceGaussianCurvature g (framedExpMap g p z))*χ z^2*metricCartesianAreaDensity b z) at mass
  rw [agreement] at mass
  exact mass.trans (finite_intrinsic_stable_mass_without_injectivity g p positiveN domain
    nonpositive stable nonnegativeD bound)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_exponential_patch_mass_without_injectivity
