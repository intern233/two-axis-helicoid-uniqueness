import TwoAxisHelicoid.FiniteImmersedGaussChart
import TwoAxisHelicoid.FiniteExponentialImmersionMetric
import TwoAxisHelicoid.PolarAreaDensity
import TwoAxisHelicoid.EuclideanUnitChartNormal

/-!
# Minimal immersions in geodesic polar (Gauss) coordinates

`GaussPolarImmersion F b κ R` packages, on the parameter disk `D_R`, a smooth minimal immersion
`F : ℂ → ℝ³` with induced metric coefficients `b` in Gauss form (`b z z v = ⟨z, v⟩`) and
curvature scale `κ` (`‖dN v‖ = κ ‖dF v‖`). The exponential map of a nonpositively curved
minimal surface gives one (`exponential_gaussPolarImmersion`); all the planar analysis of
CM II Lemma 1.10 is done for this package.

Basic consequences: radial segments have unit speed (`GaussPolarImmersion.radial_speed`) and the
metric circles `θ ↦ r e^{iθ}` have speed `signedPolarDensity b (r + θ i)`
(`GaussPolarImmersion.circle_speed`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A smooth minimal immersion of the parameter disk `D_R` in Gauss coordinates, with
metric coefficients `b` and curvature scale `κ`. -/
structure GaussPolarImmersion (F : ℂ → Fin 3 → ℝ) (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (κ : ℂ → ℝ) (R : ℝ) : Prop where
  smooth : ∀ z ∈ ball (0:ℂ) R, ContDiffAt ℝ ∞ F z
  immersion : ∀ z ∈ ball (0:ℂ) R, Function.Injective (fderiv ℝ F z)
  minimal : ∀ z ∈ ball (0:ℂ) R, coordinateMeanCurvature F z = 0
  metric : ∀ z ∈ ball (0:ℂ) R, ∀ v w,
    ⟪coordinateToEuclidean (fderiv ℝ F z v), coordinateToEuclidean (fderiv ℝ F z w)⟫ = b z v w
  gauss : ∀ z ∈ ball (0:ℂ) R, ∀ v, b z z v = ⟪z, v⟫
  curvature : ∀ z ∈ ball (0:ℂ) R, ∀ v, ‖fderiv ℝ (euclideanUnitChartNormal F) z v‖ =
    κ z * ‖coordinateToEuclidean (fderiv ℝ F z v)‖
  nonnegative : ∀ z, 0 ≤ κ z

/-- The exponential map of a nonpositively curved minimal surface is a Gauss polar immersion. -/
theorem exponential_gaussPolarImmersion {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w)=g.inner p v w)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (p : M) {R : ℝ} (positiveR : 0 < R)
    (domain : ∀ z∈ball (0:ℂ) (3*R),normalFrame g p z∈expDomain g p)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v≤0) :
    GaussPolarImmersion (Y ∘ framedExpMap g p) (hadamardMetricCoefficients g p)
      (fun z => surfaceCurvatureScale Y (framedExpMap g p z)) R := by
  have inner : ball (0:ℂ) R ⊆ ball (0:ℂ) (3*R) := ball_subset_ball (by linarith)
  have data (z : ℂ) (hz : z ∈ ball (0:ℂ) R) :=
    finite_exponential_immersed_coordinate_data g smooth isometric regular minimal p
      positiveR domain nonpositive hz
  have metricData := finite_exponential_metric_data g p isOpen_ball
    (fun w hw => domain w (inner hw)) nonpositive
  refine ⟨fun z hz => (data z hz).1, fun z hz => (data z hz).2.1, fun z hz => (data z hz).2.2,
    fun z hz v w => finite_exponential_immersion_metric g smooth isometric p (domain z (inner hz)) v w,
    fun z hz v => metricData.2.2.2.1 z hz v, ?_, fun z => surfaceCurvatureScale_nonnegative Y _⟩
  intro z hz v
  exact continuous_minimal_parameter_chart_curvature regular minimal
    (s := framedExpMap g p) (u := z)
    (contMDiffAt_framedExpMap g p (domain z (inner hz))).continuousAt (by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact ⟨(data w hw).1,(data w hw).2.1⟩) v

namespace GaussPolarImmersion
variable {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {κ : ℂ → ℝ} {R : ℝ}

/-- In Gauss coordinates, `b (t u) u v = ⟨u, v⟩` along the ray through `u`. -/
theorem gauss_ray (h : GaussPolarImmersion F b κ R) {u : ℂ} {t : ℝ} (ht : t ≠ 0)
    (hz : t • u ∈ ball (0:ℂ) R) (v : ℂ) : b (t • u) u v = ⟪u, v⟫ := by
  have g0 := h.gauss _ hz v
  rw [ContinuousLinearMap.map_smul₂, smul_eq_mul, real_inner_smul_left] at g0
  exact mul_left_cancel₀ ht g0

/-- Radial segments have unit speed. -/
theorem radial_speed (h : GaussPolarImmersion F b κ R) {u : ℂ} (unit : ‖u‖ = 1) {t : ℝ}
    (ht : t ≠ 0) (hz : t • u ∈ ball (0:ℂ) R) :
    ‖coordinateToEuclidean (fderiv ℝ F (t • u) u)‖ = 1 := by
  have m := h.metric _ hz u u
  rw [real_inner_self_eq_norm_sq, h.gauss_ray ht hz u, real_inner_self_eq_norm_sq, unit] at m
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp m

theorem circleMap_zero_eq_polar (r θ : ℝ) :
    circleMap 0 r θ = polarCartesian (polarParameterCLM (r, θ)) := by
  have hre : (polarParameterCLM (r, θ)).re = r := by simp
  have him : (polarParameterCLM (r, θ)).im = θ := by simp
  rw [circleMap_zero, polarCartesian, polarUnitDirection, Complex.real_smul, hre, him]

theorem circleMap_derivative_eq_polar (r θ : ℝ) :
    circleMap 0 r θ * I = r • polarTransverse (polarParameterCLM (r, θ)) := by
  have him : (polarParameterCLM (r, θ)).im = θ := by simp
  rw [circleMap_zero, polarTransverse, polarUnitDirection, Complex.real_smul, him]
  ring

/-- Metric circles `θ ↦ r e^{iθ}` have speed `signedPolarDensity b (r + θ i)`. -/
theorem circle_speed (h : GaussPolarImmersion F b κ R) {r θ : ℝ} (hr : 0 ≤ r)
    (hz : circleMap 0 r θ ∈ ball (0:ℂ) R) :
    ‖coordinateToEuclidean (fderiv ℝ F (circleMap 0 r θ) (circleMap 0 r θ * I))‖ =
      signedPolarDensity b (polarParameterCLM (r, θ)) := by
  have hre : (polarParameterCLM (r, θ)).re = r := by simp
  have value : signedPolarDensity b (polarParameterCLM (r, θ)) =
      r * Real.sqrt (b (circleMap 0 r θ) (polarTransverse (polarParameterCLM (r, θ)))
        (polarTransverse (polarParameterCLM (r, θ)))) := by
    rw [signedPolarDensity, polarAngularFactor, hre, ← circleMap_zero_eq_polar]
  have hb : b (circleMap 0 r θ) (circleMap 0 r θ * I) (circleMap 0 r θ * I) =
      r ^ 2 * b (circleMap 0 r θ) (polarTransverse (polarParameterCLM (r, θ)))
        (polarTransverse (polarParameterCLM (r, θ))) := by
    rw [circleMap_derivative_eq_polar, ContinuousLinearMap.map_smul₂, map_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  have m := h.metric _ hz (circleMap 0 r θ * I) (circleMap 0 r θ * I)
  rw [real_inner_self_eq_norm_sq, hb] at m
  have hnonneg : 0 ≤ b (circleMap 0 r θ) (polarTransverse (polarParameterCLM (r, θ)))
      (polarTransverse (polarParameterCLM (r, θ))) := by
    rw [← h.metric _ hz, real_inner_self_eq_norm_sq]
    positivity
  have hs := Real.sq_sqrt hnonneg
  rw [value]
  have hrs : 0 ≤ r * Real.sqrt (b (circleMap 0 r θ) (polarTransverse (polarParameterCLM (r, θ)))
      (polarTransverse (polarParameterCLM (r, θ)))) := mul_nonneg hr (Real.sqrt_nonneg _)
  refine (sq_eq_sq₀ (norm_nonneg _) hrs).mp ?_
  rw [m, mul_pow, hs]

end GaussPolarImmersion

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.exponential_gaussPolarImmersion
#print axioms TwoAxisHelicoid.GaussPolarImmersion.radial_speed
#print axioms TwoAxisHelicoid.GaussPolarImmersion.circle_speed
