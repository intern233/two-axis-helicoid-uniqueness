import TwoAxisHelicoid.AnalyticPlaneLaplacian
import TwoAxisHelicoid.LocalMinimumLaplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology InnerProductSpace Laplacian
open scoped Topology ContDiff

/-- Horizontal coordinates in isothermal coordinates with height Re(z)
satisfy the sharp numerator bound for the logarithmic radial barrier. -/
theorem conformal_log_radial_numerator (x y a b c d : ℝ)
    (equal : a^2+b^2+1=c^2+d^2) (orth : a*c+b*d=0) :
    2*(x^2+y^2)*(a^2+b^2+c^2+d^2)-4*((x*a+y*b)^2+(x*c+y*d)^2)
      ≤ 2*(x^2+y^2) := by
  let A := a^2+c^2-b^2-d^2
  let B := 2*(a*b+c*d)
  have unit : A^2+B^2=1 := by
    have id : A^2+B^2=(c^2+d^2-(a^2+b^2))^2+4*(a*c+b*d)^2 := by dsimp [A,B]; ring
    rw [id,← equal,orth]
    ring
  let E := y^2-x^2
  let F := -2*x*y
  have r : E^2+F^2=(x^2+y^2)^2 := by dsimp [E,F]; ring
  have id : (E*A+F*B)^2+(E*B-F*A)^2=(E^2+F^2)*(A^2+B^2) := by ring
  rw [r,unit,mul_one] at id
  have h := sq_nonneg (E*B-F*A)
  have habs : |E*A+F*B|≤|x^2+y^2| := (sq_le_sq.mp (by linarith [id] : (E*A+F*B)^2≤(x^2+y^2)^2))
  rw [abs_of_nonneg (by positivity : 0≤x^2+y^2)] at habs
  have hdot := (le_abs_self (E*A+F*B)).trans habs
  have lhs : 2*(x^2+y^2)*(a^2+b^2+c^2+d^2)-4*((x*a+y*b)^2+(x*c+y*d)^2)
      =2*(E*A+F*B) := by dsimp [E,F,A,B]; ring
  rw [lhs]
  linarith

private theorem planePartial_real_log {f : ℂ → ℝ} {z : ℂ} (df : DifferentiableAt ℝ f z)
    (nz : f z≠0) (v : ℂ) : planePartial v (fun w => Real.log (f w)) z = planePartial v f z / f z := by
  have h := (Real.hasDerivAt_log nz).hasFDerivAt.comp z df.hasFDerivAt
  have e := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h.fderiv
  change planePartial v (fun w => Real.log (f w)) z = (planePartial v f z)*(f z)⁻¹ at e
  simpa only [div_eq_mul_inv] using e

/-- Scalar second-derivative identity for a logarithm, with no
hypotheses beyond analyticity and nonvanishing at the chosen point. -/
theorem plane_laplacian_real_log {f : ℂ → ℝ} {z : ℂ} (af : AnalyticAt ℝ f z) (positive : 0<f z) :
    (Δ (fun w => Real.log (f w))) z =
      (f z*(Δ f) z-((planePartial 1 f z)^2+(planePartial I f z)^2))/(f z)^2 := by
  have nz := positive.ne'
  have logA : AnalyticAt ℝ (fun w => Real.log (f w)) z := (analyticAt_log positive).comp af
  have diff (v : ℂ) : planePartial v (planePartial v (fun w => Real.log (f w))) z =
      ((planePartial v (planePartial v f) z)*(f z)-(planePartial v f z)^2)/(f z)^2 := by
    have eq : planePartial v (fun w => Real.log (f w)) =ᶠ[𝓝 z] fun w => planePartial v f w/f w := by
      filter_upwards [af.eventually_analyticAt,af.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds nz)] with w hw hn
      exact planePartial_real_log hw.differentiableAt hn v
    have de := (hasDerivAt_inv nz).hasFDerivAt.comp z af.differentiableAt.hasFDerivAt
    have di : planePartial v (fun w => (f w)⁻¹) z = planePartial v f z * (-(f z^2)⁻¹) :=
      congrArg (fun L : ℂ →L[ℝ] ℝ => L v) de.fderiv
    have e := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (eq.fderiv_eq (𝕜:=ℝ))
    change planePartial v (planePartial v (fun w => Real.log (f w))) z =
      planePartial v (fun w => planePartial v f w/f w) z at e
    rw [e]
    simp_rw [div_eq_mul_inv]
    rw [planePartial_mul (g:=fun w => (f w)⁻¹) (planePartial_analyticAt af v).differentiableAt de.differentiableAt v,di]
    field_simp
    ring
  rw [laplacian_plane_partials logA,laplacian_plane_partials af,diff,diff]
  ring

end TwoAxisHelicoid.Paper
