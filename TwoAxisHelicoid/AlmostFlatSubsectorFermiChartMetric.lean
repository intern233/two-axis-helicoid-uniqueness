import TwoAxisHelicoid.AlmostFlatSubsectorFermiChartGauss
import TwoAxisHelicoid.PolarDiagonalMetric

/-!
# CM I §II.1, Package A11: the pulled-back metric of the Fermi chart

On the Fermi domain the pullback of `g` by `Φ(t + s i) = exp_{γ(s)} (t ν(s))` is
`dt² + G ds²` with `G = g(∂_sΦ, ∂_sΦ)` (unit-speed rays and the Gauss lemma along
the curve). `G` is smooth on the Fermi domain, `G = 1` on the base curve, and
`Φ` is a local diffeomorphism wherever `G > 0`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- `G = g(∂_sΦ, ∂_sΦ)`, the square of the Fermi density `J`. -/
def almostFlatFermiChartLateralSquare (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (z : ℂ) : ℝ :=
  pullbackMetricCoefficients g (almostFlatFermiMap g ν) z I I

theorem almost_flat_fermi_chart_parameter_eq (z : ℂ) : polarParameterCLM (z.re, z.im) = z := by
  rw [polarParameterCLM_apply]
  exact Complex.re_add_im z

variable [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- The pullback metric of the Fermi chart is `dt² + G ds²`. -/
theorem almost_flat_fermi_chart_pullback (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {z : ℂ}
    (hz : z ∈ almostFlatFermiChartDomain g ν) (u v : ℂ) :
    pullbackMetricCoefficients g (almostFlatFermiMap g ν) z u v =
      u.re * v.re + almostFlatFermiChartLateralSquare g ν z * u.im * v.im := by
  rw [← almost_flat_fermi_chart_parameter_eq z] at hz ⊢
  have radial := almost_flat_fermi_chart_radial_unit g curve.smooth curve.unit hz
  have cross := almost_flat_fermi_chart_gauss g curve hz
  let x := almostFlatFermiMap g ν (polarParameterCLM (z.re, z.im))
  let D : ℂ →L[ℝ] ℂ :=
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) (polarParameterCLM (z.re, z.im))
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner x
  have h11 : B (D 1) (D 1) = 1 := radial
  have h1I : B (D 1) (D I) = 0 := cross
  have hI1 : B (D I) (D 1) = 0 := (g.symm x _ _).trans cross
  have eu : u = u.re • (1 : ℂ) + u.im • I := by apply Complex.ext <;> simp
  have ev : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
  change B (D u) (D v) = u.re * v.re + B (D I) (D I) * u.im * v.im
  conv_lhs => rw [eu, ev]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h11, h1I, hI1]
  ring

/-- The pullback metric is `polarDiagonalBilinear J` for any `J` with `J² = G`. -/
theorem almost_flat_fermi_chart_pullback_diagonal (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {z : ℂ}
    (hz : z ∈ almostFlatFermiChartDomain g ν) {J : ℂ → ℝ}
    (square : J z ^ 2 = almostFlatFermiChartLateralSquare g ν z) :
    pullbackMetricCoefficients g (almostFlatFermiMap g ν) z = polarDiagonalBilinear J z := by
  ext u v
  rw [almost_flat_fermi_chart_pullback g curve hz, polarDiagonalBilinear_apply, square]

omit [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- `G` is smooth on the Fermi domain. -/
theorem almost_flat_fermi_chart_lateral_square_smooth (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (smoothν : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ).tangent ∞ ν) :
    ContDiffOn ℝ ∞ (almostFlatFermiChartLateralSquare g ν) (almostFlatFermiChartDomain g ν) := by
  let fermiChartDualGroup : NormedAddCommGroup (ℂ →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let fermiChartDualSpace : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let fermiChartBilinearGroup : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let fermiChartBilinearSpace : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have coefficients := contDiffOn_pullback_metric_coefficients g
    (almost_flat_fermi_chart_domain_open g smoothν) (almost_flat_fermi_chart_smooth g smoothν)
  exact (coefficients.clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- `G = 1` on the base curve. -/
theorem almost_flat_fermi_chart_lateral_square_base (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) (s : ℝ) :
    almostFlatFermiChartLateralSquare g ν (polarParameterCLM (0, s)) = 1 := by
  unfold almostFlatFermiChartLateralSquare
  rw [pullbackMetricCoefficients_apply]
  exact (almost_flat_fermi_chart_inner_congr3 g (almost_flat_fermi_chart_base g ν s)
    (almost_flat_fermi_chart_lateral_base g curve.smooth s)
    (almost_flat_fermi_chart_lateral_base g curve.smooth s)).trans (curve.speed s)

/-- `Φ` is a local diffeomorphism on every open part of the Fermi domain where `G > 0`. -/
theorem almost_flat_fermi_chart_local_diffeo (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {U : Set ℂ}
    (openU : IsOpen U) (inside : U ⊆ almostFlatFermiChartDomain g ν)
    (positive : ∀ z ∈ U, 0 < almostFlatFermiChartLateralSquare g ν z) :
    IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (almostFlatFermiMap g ν) U := by
  apply ((almost_flat_fermi_chart_smooth g curve.smooth).mono inside).isLocalDiffeomorphOn_of_isInvertible_mfderiv
    openU (by simp)
  intro z hz
  have hinj : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have p := almost_flat_fermi_chart_pullback g curve (inside hz) v v
    change g.inner (almostFlatFermiMap g ν z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) z v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) z v) = _ at p
    rw [hv, map_zero] at p
    have hG := positive z hz
    have re0 : v.re = 0 := by
      nlinarith [sq_nonneg v.re, sq_nonneg v.im, mul_nonneg hG.le (sq_nonneg v.im)]
    have im0 : v.im = 0 := by
      have : almostFlatFermiChartLateralSquare g ν z * (v.im * v.im) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hG.ne'
      · exact mul_self_eq_zero.mp h
    exact Complex.ext (re0.trans Complex.zero_re.symm) (im0.trans Complex.zero_im.symm)
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) z) :=
    LinearMap.surjective_of_injective hinj
  let D : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (almostFlatFermiMap g ν) z)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨D, ?_⟩
  rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_pullback
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_pullback_diagonal
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_lateral_square_smooth
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_lateral_square_base
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_local_diffeo
