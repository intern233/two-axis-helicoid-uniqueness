import TwoAxisHelicoid.PaperExactNormalProjectionCoordinate
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology ContDiff

/-- Away from zero height, the kernel of the derivative of central
projection is exactly the radial line. -/
theorem projective_coordinate_derivative_kernel (P:E3→L[ℝ]ℂ)(T:E3→L[ℝ]ℝ)
    (split:∀v,‖v‖≤‖P v‖+|T v|){x:E3}(hn:T x≠0):
    let f(v:E3):=(T v)⁻¹ • P v
    ContDiffAt ℝ ∞ f x ∧ ∀v:E3,fderiv ℝ f x v=0 ↔ v=(T v/T x) • x:=by
  let f(v:E3):=(T v)⁻¹ • P v
  have sm:ContDiffAt ℝ ∞ f x:=(T.contDiff.contDiffAt.inv hn).smul P.contDiff.contDiffAt
  have eq:(fun v:E3=>T v • f v)=ᶠ[𝓝 x] P:=by
    filter_upwards [(isOpen_ne_fun T.continuous continuous_const).mem_nhds hn] with v hv
    simp [f,hv]
  have diff:=((T.hasFDerivAt.smul (sm.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq eq.symm).fderiv
  have law(v:E3):P v=T x • (fderiv ℝ f x v)+T v • f x:=by
    have d:=congrArg (fun D:E3→L[ℝ]ℂ=>D v) diff
    simpa only [ContinuousLinearMap.fderiv,add_apply,
      smul_apply,ContinuousLinearMap.smulRight_apply] using d
  refine ⟨sm,?_⟩
  intro v
  constructor
  · intro kill
    have ep:P v=(T v/T x) • P x:=by
      change fderiv ℝ f x v=0 at kill
      have h:=law v
      rw [kill,smul_zero,zero_add] at h
      simpa only [f,smul_smul,div_eq_mul_inv] using h
    have ht:T v-(T v/T x)*T x=0:=by field_simp;ring
    have bd:=split (v-(T v/T x) • x)
    rw [map_sub,map_smul,ep,sub_self,norm_zero,map_sub,map_smul,smul_eq_mul,ht,abs_zero,zero_add] at bd
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bd (norm_nonneg _)))
  · intro rad
    have ep:P v=(T v/T x) • P x:=by simpa only [map_smul] using congrArg P rad
    have q:T x • fderiv ℝ f x v=0:=by
      have e:=law v
      rw [ep] at e
      have b:T v • f x=(T v/T x) • P x:=by simp only [f,smul_smul,div_eq_mul_inv]
      rw [←b] at e
      exact (add_eq_right.mp e.symm)
    exact (smul_eq_zero.mp q).resolve_left hn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.projective_coordinate_derivative_kernel
