import TwoAxisHelicoid.PaperGenuineSchwarzReflectionAtAVerticalEdge
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ComplexConjugate

/-- The boundary derivative is a real nonnegative number. The input
uses the real part of the map on the two actual sides of the corner:
zero on the edge and nonnegative in the inward normal direction. -/
theorem derivative_at_zero_of_positive_imaginary_boundary_germ
    {F:ℂ→ℂ}(hol:AnalyticAt ℂ F 0)(fz:F 0=0)
    (edge:∀ᶠ x:ℝ in 𝓝 0,(F (I*(x:ℂ))).re=0)
    (side:∀ᶠ x:ℝ in 𝓝[>] 0,0≤(F (x:ℂ)).re):
    ∃c:ℝ,0≤c ∧ HasDerivAt F (c:ℂ) 0:=by
  let a:=deriv F 0
  have D:HasDerivAt F a 0:=hol.differentiableAt.hasDerivAt
  have G:HasDerivAt (fun z:ℂ=>F (I*z)) (a*I) 0:=by
    have h:HasDerivAt (fun z:ℂ=>I*z) I 0:=by simpa using (hasDerivAt_id (0:ℂ)).const_mul I
    exact (show HasDerivAt F a (I*0) by simpa only [mul_zero] using D).comp 0 h
  have realG:HasDerivAt (fun t:ℝ=>(F (I*(t:ℂ))).re) (a*I).re 0:=G.real_of_complex
  have G0:HasDerivAt (fun t:ℝ=>(0:ℝ)) (a*I).re 0:=realG.congr_of_eventuallyEq (edge.mono fun _ h=>h.symm)
  have imag:a.im=0:=by
    have h:=G0.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
    simpa only [mul_I_re,neg_eq_zero] using h
  have hr:HasDerivAt (fun x:ℝ=>(F (x:ℂ)).re) a.re 0:=D.real_of_complex
  have slope:=hr.tendsto_slope_zero.mono_left (nhdsWithin_mono (0:ℝ) (show Ioi (0:ℝ)⊆{0}ᶜ from fun x hx=>ne_of_gt hx))
  have nonneg:0≤a.re:=by
    apply ge_of_tendsto slope
    filter_upwards [side,self_mem_nhdsWithin] with t ht tp
    change 0≤t⁻¹*((F ((0+t:ℝ):ℂ)).re-(F ((0:ℝ):ℂ)).re)
    simp only [zero_add,ofReal_zero,fz,zero_re,sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (show 0<t from tp).le) ht
  exact ⟨a.re,nonneg,(show (a.re:ℂ)=a by apply Complex.ext <;> simp [imag]) ▸ D⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.derivative_at_zero_of_positive_imaginary_boundary_germ
