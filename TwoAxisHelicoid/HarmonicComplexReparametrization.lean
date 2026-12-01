import TwoAxisHelicoid.HarmonicImmersionReparametrization

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex InnerProductSpace

/-- Complex-valued harmonic maps remain harmonic under actual local
holomorphic changes of the source parameter. -/
theorem harmonic_complex_comp_analytic {F u : ℂ → ℂ} {z : ℂ}
    (harmonic : HarmonicAt F (u z)) (analytic : AnalyticAt ℂ u z) :
    HarmonicAt (F ∘ u) z := by
  have realH := harmonic_scalar_comp_analytic (harmonic.comp_CLM reCLM) analytic
  have imagH := harmonic_scalar_comp_analytic (harmonic.comp_CLM imCLM) analytic
  have sum := (realH.comp_CLM ofRealCLM).add
    (imagH.comp_CLM (ContinuousLinearMap.toSpanSingleton ℝ I))
  convert sum using 1
  funext w
  change F (u w)=((F (u w)).re:ℂ)+(F (u w)).im • I
  simpa only [Complex.real_smul] using (Complex.re_add_im (F (u w))).symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_complex_comp_analytic
