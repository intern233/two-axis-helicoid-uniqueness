import TwoAxisHelicoid.LocalIsometryIntrinsicStability
import TwoAxisHelicoid.BallChartIntrinsicStability
import TwoAxisHelicoid.IntrinsicGaussianContinuity
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.LocalDiffeomorph.Open

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (U : TopologicalSpace.Opens ℂ) : SigmaCompactSpace U := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Actual stability transfers to a planar local parametrization even
when the parametrization is not globally injective. -/
theorem intrinsic_stability_local_parametrization
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {V : M → ℝ} (continuousV : Continuous V)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g V f)
    {F : ℂ → M} {R : ℝ} (positiveR : 0<R)
    (localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (ball (0:ℂ) (3*R)))
    {u : ℂ → ℝ} (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (support : tsupport u⊆ball (0:ℂ) R) :
    0≤planarMetricJacobiEnergy (pullbackMetricCoefficients g F) (V ∘ F) u := by
  let b := pullbackMetricCoefficients g F
  have smoothB : ContDiffOn ℝ ∞ b (ball (0:ℂ) (3*R)) :=
    contDiffOn_pullback_metric_coefficients g isOpen_ball localF.contMDiffOn
  have symmetric (z : ℂ) (_ : z∈ball (0:ℂ) (3*R)) (v w : ℂ) : b z v w=b z w v := g.symm _ _ _
  have positive (z : ℂ) (hz : z∈ball (0:ℂ) (3*R)) (v : ℂ) (hv : v≠0) : 0<b z v v :=
    pullbackMetricCoefficients_pos g ((localF ⟨z,hz⟩).mfderivToContinuousLinearEquiv (by simp)).injective hv
  let c := radialMetricExtension b R
  obtain ⟨h,coefficients⟩ := exists_planar_metric_of_coefficients c
    (radialMetricExtension_smooth positiveR smoothB)
    (radialMetricExtension_symmetric positiveR symmetric)
    (radialMetricExtension_positive positiveR positive)
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0:ℂ) R,isOpen_ball⟩
  have localU : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F U :=
    fun x => localF ⟨x,ball_subset_ball (by linarith : R≤3*R) x.property⟩
  have derivative (x : U) :
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : U => F z) x=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (x:ℂ) := by
    have chain := mfderiv_comp x ((localU x).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)).mdifferentiableAt (by simp))
    rw [mfderiv_subtype_val] at chain
    exact chain.trans (by ext v; rfl)
  have same (x : U) (v w : TangentSpace 𝓘(ℝ,ℂ) x) :
      (h.restrictOpen U).inner x v w=g.inner (F x)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : U => F z) x v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun z : U => F z) x w) := by
    rw [derivative,SmoothRiemannianMetric.restrictOpen_inner]
    exact (coefficients x v w).trans (congrArg (fun B => B v w)
      (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp x.property).le))
  have inequality := intrinsic_jacobi_stability_local_isometry (h.restrictOpen U) g
    (isLocalDiffeomorph_restrict_open U localU) same continuousV stable
    (smooth.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞)))
    (compactSupport_restrict_to_containing_open U compact support)
  change 0 ≤ intrinsicJacobiEnergy (h.restrictOpen U) ((V ∘ F) ∘ Subtype.val)
    (u ∘ Subtype.val) at inequality
  rw [intrinsicJacobiEnergy_restrictOpen h U (V ∘ F) smooth.contMDiff support,
    ←planarMetricJacobiEnergy_eq_intrinsic] at inequality
  have equalEnergy : planarMetricJacobiEnergy (planarMetricCoefficients h) (V ∘ F) u=
      planarMetricJacobiEnergy b (V ∘ F) u := by
    apply planarMetricJacobiEnergy_congr_on_support
    · intro z hz
      ext v w
      exact (coefficients z v w).trans (congrArg (fun B => B v w)
        (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp (support hz)).le))
    · intro z _
      rfl
  rwa [equalEnergy] at inequality

/-- Gaussian-potential stability in an arbitrary local parametrization;
both potential regularity and curvature naturality are proved. -/
theorem intrinsic_gaussian_stability_local_parametrization
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2*surfaceGaussianCurvature g x) f)
    {F : ℂ → M} {R : ℝ} (positiveR : 0<R)
    (localF : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (ball (0:ℂ) (3*R)))
    {u : ℂ → ℝ} (smooth : ContDiff ℝ ∞ u) (compact : HasCompactSupport u)
    (support : tsupport u⊆ball (0:ℂ) R) :
    0≤planarMetricJacobiEnergy (pullbackMetricCoefficients g F)
      (fun z => -2*coefficientSectional (pullbackMetricCoefficients g F) z 1 Complex.I) u := by
  have continuousV : Continuous (fun x => -2*surfaceGaussianCurvature g x) :=
    continuous_const.mul (surfaceGaussianCurvature_continuous g)
  have inequality := intrinsic_stability_local_parametrization g
    continuousV stable positiveR localF smooth compact support
  have equalEnergy : planarMetricJacobiEnergy (pullbackMetricCoefficients g F)
      ((fun x => -2*surfaceGaussianCurvature g x) ∘ F) u=
      planarMetricJacobiEnergy (pullbackMetricCoefficients g F)
        (fun z => -2*coefficientSectional (pullbackMetricCoefficients g F) z 1 Complex.I) u := by
    apply planarMetricJacobiEnergy_congr_on_support (fun _ _ => rfl)
    intro z hz
    rw [local_diffeomorph_gaussian_curvature g
      (localF ⟨z,ball_subset_ball (by linarith : R≤3*R) (support hz)⟩)]
    rfl
  rwa [equalEnergy] at inequality

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsic_gaussian_stability_local_parametrization
