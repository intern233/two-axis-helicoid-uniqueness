import TwoAxisHelicoid.ActualFiniteGaussCurvature
import TwoAxisHelicoid.HarmonicChartGreenIdentities

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Filter Topology Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- The Jacobi potential density is the actual squared differential
of the Euclidean unit normal, summed in the conformal coordinate basis. -/
theorem jacobiPotentialDensity_normal_energy {X : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (openU : IsOpen U) (analytic : AnalyticOnNhd ℝ X U)
    (conformal : ∀ z∈U,ConformalCoordinateDerivatives X z)
    (regular : ∀ z∈U,Function.Injective (fderiv ℝ X z))
    {z : ℂ} (inside : z∈U) :
    jacobiPotentialDensity X z=‖fderiv ℝ (euclideanUnitChartNormal X) z 1‖^2+
      ‖fderiv ℝ (euclideanUnitChartNormal X) z I‖^2 := by
  have normal : euclideanUnitChartNormal X=ᶠ[𝓝 z] coordinateToEuclidean ∘ harmonicChartNormal X := by
    filter_upwards [openU.mem_nhds inside] with w hw
    rw [euclidean_chart_normal_eq_unitCross]
    exact congrArg coordinateToEuclidean
      (harmonicChartNormal_data (analytic w hw) (conformal w hw) (regular w hw)).2.2.2.2.1.symm
  have smoothNormal := (harmonicChartNormal_data (analytic z inside)
    (conformal z inside) (regular z inside)).1.differentiableAt
  have derivative : fderiv ℝ (euclideanUnitChartNormal X) z=
      coordinateToEuclidean.comp (fderiv ℝ (harmonicChartNormal X) z) :=
    normal.fderiv_eq.trans (coordinateToEuclidean.hasFDerivAt.comp z smoothNormal.hasFDerivAt).fderiv
  have squared (v : ℂ) : ‖fderiv ℝ (euclideanUnitChartNormal X) z v‖^2=
      planePartial v (harmonicChartNormal X) z ⬝ᵥ planePartial v (harmonicChartNormal X) z := by
    rw [derivative,ContinuousLinearMap.comp_apply,←real_inner_self_eq_norm_sq,
      coordinateToEuclidean_apply,EuclideanSpace.inner_toLp_toLp,star_trivial]
    rfl
  rw [squared,squared]
  rfl

/-- In a normalized finite Gauss parametrization the true Jacobi
potential is the spherical energy density, including its exact factor. -/
theorem actual_finite_gauss_jacobi_potential
    {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {U : Set ℂ}
    (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ g U)
    (derivative : ∀ z∈U,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    {z : ℂ} (inside : z∈U) :
    jacobiPotentialDensity X z=8*‖deriv g z‖^2/(1+normSq (g z))^2 := by
  obtain ⟨smooth,_,regular⟩ := actual_finite_gauss_primitive_regular openU analytic derivative
  have conformal (w : ℂ) (hw : w∈U) : ConformalCoordinateDerivatives X w := by
    have nonzero : finiteGaussTriple (g w) 1≠0 := by
      intro zero
      have horizontal := finiteGaussTriple_horizontal (g w) 1
      rw [zero] at horizontal
      norm_num [nullHorizontalMinus] at horizontal
    obtain ⟨_,aa,bb,ab⟩ := nullRealDerivative_conformal (finiteGaussTriple_null (g w) 1) nonzero
    apply (conformalCoordinateDerivatives_iff_dot (derivative w hw).differentiableAt).mpr
    constructor
    · simpa only [(derivative w hw).fderiv,dotProduct,pow_two] using aa.trans bb.symm
    · simpa only [(derivative w hw).fderiv,dotProduct] using ab
  rw [jacobiPotentialDensity_normal_energy openU smooth conformal (fun w hw => (regular w hw).1) inside,
    actual_finite_gauss_normal_derivative openU analytic derivative inside,
    actual_finite_gauss_normal_derivative openU analytic derivative inside,
    norm_one,Complex.norm_I,mul_one]
  have nonzero : 1+normSq (g z)≠0 := ne_of_gt (by linarith [normSq_nonneg (g z)])
  field_simp [nonzero]
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actual_finite_gauss_jacobi_potential
