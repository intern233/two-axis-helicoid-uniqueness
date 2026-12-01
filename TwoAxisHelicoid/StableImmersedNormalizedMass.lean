import TwoAxisHelicoid.FiniteImmersedGaussChart
import TwoAxisHelicoid.LocalGaussMetricMass
import TwoAxisHelicoid.FiniteExponentialMetricMass
import TwoAxisHelicoid.FiniteExponentialChartMetric

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology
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

/-- A normalized stable minimal surface forces incompatible positive
local mass and arbitrarily small large-scale mass. All Gauss coordinates,
their actual metric, and the measure comparison are constructed here.
Neither exponential injectivity nor a Gauss chart is a premise. -/
theorem stable_immersed_normalized_exponential_mass
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) (one : surfaceCurvatureScale Y p=1)
    {n : ℕ} (positiveN : 0<n)
    (domain : ∀ z∈ball (0:ℂ) (3*(3*(8*(4:ℝ)^n))),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0)
    (curvature : ∀ z∈ball (0:ℂ) (1/32),surfaceCurvatureScale Y (framedExpMap g p z)≤2)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    {D ρ : ℝ} (nonnegativeD : 0≤D)
    (bound : ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D)
    (positiveρ : 0<ρ) (small : ρ < min ((1/4096)/4) ((1/4096)^2/(128*6))) :
    Real.pi*ρ^2/(8*(1+(6:ℝ)^2)^2)≤324*(16*Real.pi/5)*D^2/(n:ℝ) := by
  let b := hadamardMetricCoefficients g p
  have power : (1:ℝ)≤(4:ℝ)^n := one_le_pow₀ (by norm_num)
  have smallDomain (z : ℂ) (hz : z∈ball (0:ℂ) 3) : normalFrame g p z∈expDomain g p :=
    domain z (ball_subset_ball (by linarith : 3≤3*(3*(8*(4:ℝ)^n))) hz)
  have data := finite_exponential_metric_data g p isOpen_ball smallDomain nonpositive
  obtain ⟨h,coefficients⟩ := exists_planar_metric_of_coefficients (radialMetricExtension b 1)
    (radialMetricExtension_smooth (by norm_num) (by simpa only [mul_one] using data.1))
    (radialMetricExtension_symmetric (by norm_num) (by simpa only [mul_one] using data.2.1))
    (radialMetricExtension_positive (by norm_num) (by simpa only [mul_one] using data.2.2.1))
  have same (z : ℂ) (hz : z∈ball (0:ℂ) 1) : planarMetricCoefficients h z=b z := by
    ext v w
    exact (coefficients z v w).trans (congrArg (fun B => B v w)
      (radialMetricExtension_eq_on_inner b (by norm_num) (mem_ball_zero_iff.mp hz).le))
  obtain ⟨Φ,G,center,source,analytic,representation,normalization⟩ :=
    finite_normalized_immersed_gauss_chart g smooth isometric regular minimal p one
      (fun z hz => smallDomain z (ball_subset_ball (by norm_num : 3*((1:ℝ)/32)≤3) hz))
      nonpositive curvature
  let X := (Y ∘ framedExpMap g p) ∘ (Φ : ℂ → ℂ)
  have localMetric (z : ℂ) (hz : z∈ball (0:ℂ) (1/4096)) (v w : ℂ) :
      pullbackMetricCoefficients h Φ z v w=
        inner ℝ (coordinateToEuclidean (fderiv ℝ X z v)) (coordinateToEuclidean (fderiv ℝ X z w)) := by
    have hs : z∈Φ.source := by rwa [source]
    have image := (representation z hz).1
    exact finite_exponential_chart_metric g smooth isometric p h
      ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hs)).contDiffAt.differentiableAt (by simp))
      (smallDomain _ (ball_subset_ball (by norm_num : (1:ℝ)/64≤3) image))
      (same _ (ball_subset_ball (by norm_num : (1:ℝ)/64≤1) image)) v w
  have lower := actual_local_gauss_surface_mass_lower h Φ
    (by norm_num : (0:ℝ)<1/4096) (by norm_num : (0:ℝ)<6) positiveρ small
    (by rw [source]) analytic (fun z hz => (representation z hz).2.1)
    (fun z hz => (representation z hz).2.2) localMetric normalization
  have inside : closedBall (0:ℂ) ρ⊆ball (0:ℂ) (1/4096) :=
    closedBall_subset_ball ((small.trans_le (min_le_left _ _)).trans (by norm_num))
  have compact : IsCompact (Φ '' closedBall (0:ℂ) ρ) :=
    (isCompact_closedBall (0:ℂ) ρ).image_of_continuousOn (Φ.contMDiffOn_toFun.continuousOn.mono
      (by rw [source]; exact inside))
  have central : Φ '' closedBall (0:ℂ) ρ⊆closedBall (0:ℂ) (1/4) := by
    rintro z ⟨w,hw,rfl⟩
    exact ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/64≤1/4)
      ((representation w (inside hw)).1))
  exact lower.trans (finite_exponential_metric_patch_mass g p positiveN domain nonpositive stable
    nonnegativeD bound h same compact.isClosed.measurableSet central)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_immersed_normalized_exponential_mass
