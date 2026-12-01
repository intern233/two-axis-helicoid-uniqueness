import TwoAxisHelicoid.BallChartIntrinsicStability

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Metric
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- The metric of any actual partial chart extends smoothly from an
inner ball to the plane. Positivity and agreement are constructed from
the chart differential, rather than supplied as extra chart data. -/
theorem exists_ball_chart_metric_extension
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {R : ℝ} (positiveR : 0<R) (domain : ball (0:ℂ) (3*R) ⊆ Φ.source) :
    ∃ h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ,∀ z∈closedBall (0:ℂ) R,
      planarMetricCoefficients h z=pullbackMetricCoefficients g Φ z := by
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
  refine ⟨h,?_⟩
  intro z hz
  ext v w
  exact (coefficients z v w).trans (congrArg (fun B => B v w)
    (radialMetricExtension_eq_on_inner b positiveR (mem_closedBall_zero_iff.mp hz)))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.exists_ball_chart_metric_extension
