import TwoAxisHelicoid.LocalFiniteGaussDevelopment

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

theorem finiteGaussTriple_null (g l : ℂ) : ComplexNull (finiteGaussTriple g l) := by
  change ((1-g^2)*l/2)^2+(I*(1+g^2)*l/2)^2+(g*l)^2=0
  linear_combination (1+g^2)^2*l^2/4 * Complex.I_sq

theorem finiteGaussTriple_horizontal (g l : ℂ) : nullHorizontalMinus (finiteGaussTriple g l) = l := by
  change (1-g^2)*l/2-I*(I*(1+g^2)*l/2)=l
  linear_combination -(1+g^2)*l/2 * Complex.I_sq

theorem finiteGaussTriple_derivative_scale (g l v : ℂ) :
    nullRealDerivative (finiteGaussTriple g l) v =
      nullRealDerivative (finiteGaussTriple g 1) (v*l) := by
  ext j
  simp only [nullRealDerivative_apply]
  apply congrArg Complex.re
  fin_cases j <;> dsimp [finiteGaussTriple] <;> ring

/-- The full physical differential is reconstructed from the measured
Gauss coordinate and the actual horizontal development form. This is a
pointwise identity for any regular minimal parametrization. -/
theorem minimal_chart_finite_gauss_differential {X : ℂ → Fin 3 → ℝ} {a : ℂ}
    (data : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ X z ∧ Function.Injective (fderiv ℝ X z) ∧
      coordinateMeanCurvature X z = 0)
    (bound : unitCrossNormal (fderiv ℝ X a 1) (fderiv ℝ X a I) 2 ≤ 15/16) :
    fderiv ℝ X a = (nullRealDerivative (finiteGaussTriple (measuredChartGauss X a) 1)).comp
      (physicalHorizontalForm X a) := by
  obtain ⟨k, ka, orientation, _, complexData⟩ := positive_minimal_change_of_coordinates data
  let Y := X ∘ k.symm
  let p := immersionComplexCoefficient Y (k a)
  obtain ⟨_, hp, np, dY⟩ := complexData.self_of_nhds
  have dk := (orientation.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have same : X =ᶠ[𝓝 a] Y ∘ k := by
    filter_upwards [k.open_source.mem_nhds ka] with z hz
    exact congrArg X (k.left_inv hz).symm
  obtain ⟨normal, form⟩ := physicalHorizontalForm_pullback same dY.differentiableAt
    dk.differentiableAt orientation.self_of_nhds.2
  rw [dY.fderiv] at normal
  rw [normal] at bound
  obtain ⟨nonzero, measured, _⟩ := null_gauss_chart_of_normal_bound hp np bound
  have gauss : measuredChartGauss X a = nullGauss p := by
    unfold measuredChartGauss
    rw [normal]
    exact measured
  have horizontal (v : ℂ) : physicalHorizontalForm X a v = fderiv ℝ k a v * nullHorizontalMinus p := by
    rw [form]
    change horizontalNullCovector (unitCrossNormal (fderiv ℝ Y (k a) 1) (fderiv ℝ Y (k a) I))
      (fderiv ℝ Y (k a) (fderiv ℝ k a v)) = _
    rw [dY.fderiv]
    exact horizontalNullCovector_of_null hp np _
  have derivative := (dY.comp a dk).congr_of_eventuallyEq same
  rw [derivative.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, horizontal, gauss]
  exact (congrArg (fun q => nullRealDerivative q (fderiv ℝ k a v))
    (null_in_finite_gauss_chart hp nonzero)).trans
      (finiteGaussTriple_derivative_scale _ _ _)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finiteGaussTriple_null
#print axioms TwoAxisHelicoid.minimal_chart_finite_gauss_differential
