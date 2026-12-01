import TwoAxisHelicoid.PlanarJacobiPartialChart
import TwoAxisHelicoid.PlanarCoefficientMetric
import TwoAxisHelicoid.GaussianCurvatureCoordinates

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Intrinsic stability implies the actual inverse-metric coordinate
inequality on any ball contained with margin in a genuine partial chart.
The global coefficient extension is constructed inside the proof. -/
theorem intrinsic_stability_ball_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (V : M → ℝ)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g V f)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {R : ℝ} (positiveR : 0<R) (domain : ball (0:ℂ) (3*R)⊆Φ.source)
    {u : ℂ → ℝ} (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (support : tsupport u⊆ball (0:ℂ) R) :
    0≤planarMetricJacobiEnergy (pullbackMetricCoefficients g Φ) (V ∘ Φ) u := by
  let b := pullbackMetricCoefficients g Φ
  have smoothB : ContDiffOn ℝ ∞ b (ball (0:ℂ) (3*R)) :=
    contDiffOn_pullback_metric_coefficients g isOpen_ball (Φ.contMDiffOn_toFun.mono domain)
  have symmetric (z : ℂ) (_ : z∈ball (0:ℂ) (3*R)) (v w : ℂ) : b z v w=b z w v :=
    g.symm _ _ _
  have positive (z : ℂ) (hz : z∈ball (0:ℂ) (3*R)) (v : ℂ) (hv : v≠0) : 0<b z v v := by
    have isLocal : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Φ : ℂ → M) z :=
      ⟨Φ,domain hz,fun _ _ => rfl⟩
    exact pullbackMetricCoefficients_pos g
      (isLocal.mfderivToContinuousLinearEquiv (by simp)).injective hv
  let c := radialMetricExtension b R
  obtain ⟨h,coefficients⟩ := exists_planar_metric_of_coefficients c
    (radialMetricExtension_smooth positiveR smoothB)
    (radialMetricExtension_symmetric positiveR symmetric)
    (radialMetricExtension_positive positiveR positive)
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) R,isOpen_ball⟩
  have within : (U : Set ℂ)⊆Φ.source :=
    (ball_subset_ball (by linarith : R≤3*R)).trans domain
  have same (x : U) (v w : ℂ) : h.inner (x:ℂ) v w=
      g.inner (Φ x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) w) := by
    have inner : ‖(x:ℂ)‖≤R := (mem_ball_zero_iff.mp x.property).le
    exact (coefficients x v w).trans (congrArg (fun B => B v w)
      (radialMetricExtension_eq_on_inner b positiveR inner))
  have inequality := intrinsic_stability_implies_partial_coordinate_stability
    g V stable Φ within h same smooth compact support
  have equalEnergy : planarMetricJacobiEnergy (planarMetricCoefficients h) (V ∘ Φ) u=
      planarMetricJacobiEnergy b (V ∘ Φ) u := by
    apply planarMetricJacobiEnergy_congr_on_support
    · intro z hz
      ext v w
      exact (coefficients z v w).trans (congrArg (fun B => B v w)
        (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp (support hz)).le))
    · intro z _
      rfl
  rwa [equalEnergy] at inequality

/-- The potential in local Gaussian coordinates is derived from the
actual intrinsic Gaussian curvature, using curvature naturality. -/
theorem intrinsic_gaussian_stability_ball_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {R : ℝ} (positiveR : 0<R) (domain : ball (0:ℂ) (3*R)⊆Φ.source)
    {u : ℂ → ℝ} (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (support : tsupport u⊆ball (0:ℂ) R) :
    0≤planarMetricJacobiEnergy (pullbackMetricCoefficients g Φ)
      (fun z => -2*coefficientSectional (pullbackMetricCoefficients g Φ) z 1 Complex.I) u := by
  have inequality := intrinsic_stability_ball_chart g
    (fun x => -2*surfaceGaussianCurvature g x) stable Φ positiveR domain smooth compact support
  have equalEnergy : planarMetricJacobiEnergy (pullbackMetricCoefficients g Φ)
      ((fun x => -2*surfaceGaussianCurvature g x) ∘ Φ) u=
      planarMetricJacobiEnergy (pullbackMetricCoefficients g Φ)
        (fun z => -2*coefficientSectional (pullbackMetricCoefficients g Φ) z 1 Complex.I) u := by
    apply planarMetricJacobiEnergy_congr_on_support (fun _ _ => rfl)
    intro z hz
    have isLocal : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Φ : ℂ → M) z :=
      ⟨Φ,domain (ball_subset_ball (by linarith : R≤3*R) (support hz)),fun _ _ => rfl⟩
    rw [local_diffeomorph_gaussian_curvature g isLocal]
    rfl
  rwa [equalEnergy] at inequality

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsic_gaussian_stability_ball_chart
