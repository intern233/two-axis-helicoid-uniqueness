import TwoAxisHelicoid.PaperPuncturedWinding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Order

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology ComplexConjugate

/-- In a puncture chart a regular point-fixing holomorphic change of variable
has the form z * exp L(z), where the logarithmic correction is analytic at zero. -/
theorem regular_chart_log_factor {k : ℂ → ℂ} (ak : AnalyticAt ℂ k 0)
    (k0 : k 0 = 0) (kn : deriv k 0 ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), k z = z * exp (L z) := by
  obtain ⟨u,au,hu⟩ := ak.exists_eventuallyEq_sum_add_pow_mul 1
  have eq : k =ᶠ[𝓝 (0:ℂ)] fun z => z * u z := by
    filter_upwards [hu] with z h
    simpa [Finset.sum_range_succ,k0,smul_eq_mul] using h
  have d := (hasDerivAt_id (0:ℂ)).fun_mul au.differentiableAt.hasDerivAt
  have u0 : u 0 ≠ 0 := by
    apply mt _ kn
    intro h
    rw [eq.deriv_eq]
    simpa [h,id_eq] using d.deriv
  let a := log (u 0)
  have pa : exp a = u 0 := exp_log u0
  have ae : AnalyticAt ℂ exp a := analyticAt_cexp
  have dn : deriv exp a ≠ 0 := by rw [Complex.deriv_exp]; exact exp_ne_zero _
  let h := ae.hasStrictDerivAt.localInverse _ _ _ dn
  have ah : AnalyticAt ℂ h (u 0) := pa ▸ ae.analyticAt_localInverse dn
  have inv : ∀ᶠ w in 𝓝 (u 0), exp (h w)=w := pa ▸ ae.hasStrictDerivAt.eventually_right_inverse dn
  refine ⟨h ∘ u,ah.comp au,?_⟩
  filter_upwards [eq,au.continuousAt.tendsto.eventually inv] with z he hv
  exact he.trans (congrArg (fun q => z * q) hv.symm)

end TwoAxisHelicoid.Paper
