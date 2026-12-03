import TwoAxisHelicoid.PaperArbitraryChartShape
import TwoAxisHelicoid.RealCoefficientSymmetry
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Topology
open scoped Topology

/-- At any regular nonzero Gauss value there is an actual local logarithm and
its derivative computes the complex gradient of log of the norm. No choice
of a global logarithm or vanishing winding is needed. -/
theorem local_log_and_log_norm_gradient {g : ℂ → ℂ} {z : ℂ}
    (a : AnalyticAt ℂ g z) (n : g z≠0) :
    ∃ L : ℂ → ℂ, DifferentiableAt ℂ L z ∧ g =ᶠ[𝓝 z] (fun w => exp (L w)) ∧
      deriv L z=logDeriv g z ∧
      scalarComplexCoefficient (fun w => Real.log ‖g w‖) z=logDeriv g z := by
  let h := fun w => g w/g z
  let L := fun w => Complex.log (h w)+Complex.log (g z)
  have unit : h z=1 := div_self n
  have slit : h z∈slitPlane := unit ▸ one_mem_slitPlane
  have dh : HasDerivAt h (deriv g z/g z) z := a.differentiableAt.hasDerivAt.div_const _
  have dL := ((Complex.hasDerivAt_log slit).comp z dh).add_const (Complex.log (g z))
  have k : HasDerivAt L (logDeriv g z) z := by
    simpa! only [L,Function.comp_apply,unit,inv_one,one_mul,logDeriv_apply] using dL
  have agree : g =ᶠ[𝓝 z] (fun w => exp (L w)) := by
    filter_upwards [a.continuousAt.eventually_ne n] with w nw
    simp only [L,h,Complex.exp_add,Complex.exp_log (div_ne_zero nw n),Complex.exp_log n,div_mul_cancel₀ _ n]
  have u : (fun w => Real.log ‖g w‖) =ᶠ[𝓝 z] (fun w => (L w).re) := by
    filter_upwards [agree] with w eq
    rw [eq,Complex.norm_exp,Real.log_exp]
  have hreal : HasFDerivAt (fun w => Real.log ‖g w‖) (realCoefficientDerivative (logDeriv g z)) z :=
    (Complex.reCLM.hasFDerivAt.comp z (k.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq u
  exact ⟨L,k.differentiableAt,agree,k.deriv,realCoefficientDerivative_injective
    ((scalarComplexCoefficient_hasFDerivAt hreal.differentiableAt).unique hreal)⟩

theorem arbitrary_shape_controls_log_derivative {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (reg : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Y w ∧ ConformalCoordinateDerivatives Y w ∧
      immersionComplexCoefficient Y w 2 ≠ 0) (ag : AnalyticAt ℂ (immersionGaussMap Y) z)
    (gn : immersionGaussMap Y z ≠ 0)
    {B : ℝ} (shape : ‖fderiv ℝ (euclideanUnitChartNormal Y) z 1‖ ≤
      B * ‖coordinateToEuclidean (fderiv ℝ Y z 1)‖) :
    4*‖logDeriv (immersionGaussMap Y) z‖ ≤ B*‖immersionComplexCoefficient Y z 2‖*
      (Real.exp (Real.log ‖immersionGaussMap Y z‖)+Real.exp (-(Real.log ‖immersionGaussMap Y z‖)))^2 := by
  obtain ⟨L,dl,lg,d,_⟩ := local_log_and_log_norm_gradient ag gn
  have e := shape_bound_controls_log_gauss_in_any_chart reg dl lg shape
  have re : Real.log ‖immersionGaussMap Y z‖=(L z).re := by rw [lg.self_of_nhds,Complex.norm_exp,Real.log_exp]
  rw [←re,d] at e
  exact e

end TwoAxisHelicoid.Paper
