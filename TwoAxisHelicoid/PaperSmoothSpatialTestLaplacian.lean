import TwoAxisHelicoid.PaperIdealAnglePlaneGreenIdentity
import TwoAxisHelicoid.PaperPhysicalDomainWeightLaplacian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Topology MeasureTheory InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace
/-- The Hessian trace of a smooth physical test against the two genuine
harmonic surface coordinate directions, without analyticity of the test. -/
theorem smooth_spatial_test_laplacian_on_harmonic_parameter
    {X:ℂ→E3} {z:ℂ} (hx:ContDiffAt ℝ ∞ X z) (harm:(Δ X) z=0)
    {ψ:E3→ℝ} (sψ:ContDiff ℝ ∞ ψ):
    let H:=fderiv ℝ (fderiv ℝ ψ) (X z)
    (Δ (ψ ∘ X)) z=H (fderiv ℝ X z 1) (fderiv ℝ X z 1)+H (fderiv ℝ X z I) (fderiv ℝ X z I):=by
  intro H
  have sd:DifferentiableAt ℝ (fderiv ℝ X) z:=(hx.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
  have hψ:Differentiable ℝ (fderiv ℝ ψ):=(sψ.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have second(v:ℂ):
      planePartial v (planePartial v (ψ ∘ X)) z =
        fderiv ℝ ψ (X z) (planePartial v (planePartial v X) z)+H (planePartial v X z) (planePartial v X z):=by
    have germ:planePartial v (ψ ∘ X)=ᶠ[𝓝 z] fun w=>fderiv ℝ ψ (X w) (planePartial v X w):=by
      filter_upwards [(hx.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)] with w hw
      exact congrArg (fun D:ℂ→L[ℝ]ℝ=>D v) (((sψ.differentiable (by simp) _).hasFDerivAt.comp w (hw.differentiableAt (by simp)).hasFDerivAt).fderiv)
    have dv:DifferentiableAt ℝ (planePartial v X) z:=((ContinuousLinearMap.apply ℝ E3 v).hasFDerivAt.comp z sd.hasFDerivAt).differentiableAt
    have d:=(((hψ (X z)).hasFDerivAt.comp z (hx.differentiableAt (by simp)).hasFDerivAt).clm_apply dv.hasFDerivAt).fderiv
    exact congrArg (fun D:ℂ→L[ℝ]ℝ=>D v) ((germ.fderiv_eq (𝕜:=ℝ)).trans d)
  have eq:=smooth_plane_laplacian_in_two_directions hx
  rw [smooth_plane_laplacian_in_two_directions (sψ.contDiffAt.comp z hx),second 1,second I]
  have sum:fderiv ℝ ψ (X z) (planePartial 1 (planePartial 1 X) z)+fderiv ℝ ψ (X z) (planePartial I (planePartial I X) z)=0:=by
    rw [←map_add,←eq,harm,map_zero]
  change _=H (planePartial 1 X z) (planePartial 1 X z)+H (planePartial I X z) (planePartial I X z)
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_spatial_test_laplacian_on_harmonic_parameter
