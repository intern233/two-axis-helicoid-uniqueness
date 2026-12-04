import TwoAxisHelicoid.PaperParabolicMaximumHessian
import TwoAxisHelicoid.PaperStatements
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
/-- The first and second jets at a quadratic upper contact are measured
in the metric induced by the actual physical parametrization. -/
theorem physical_quadratic_support_hessian {Z:ℂ→E3}{V:ℂ→ℝ}{z:ℂ}{C:ℝ}
    (zs:ContDiffAt ℝ ∞ Z z)(vs:ContDiffAt ℝ ∞ V z)
    (support:∀ᶠ u in 𝓝 z,V u-V z≤C*‖Z u-Z z‖^2):
    fderiv ℝ V z=0 ∧ ∀v:ℂ,fderiv ℝ (fderiv ℝ V) z v v≤2*C*‖fderiv ℝ Z z v‖^2:=by
  let W(u:ℂ):E3:=Z u-Z z
  let f(u:ℂ):ℝ:=V u-C*inner ℝ (W u) (W u)
  have wz:W z=0:=sub_self _
  have ws:ContDiffAt ℝ ∞ W z:=zs.sub contDiffAt_const
  have fs:ContDiffAt ℝ ∞ f z:=vs.sub (contDiffAt_const.mul (ws.inner ℝ ws))
  have mx:IsLocalMax f z:=by
    filter_upwards [support] with u h
    change V u-C*inner ℝ (W u) (W u)≤V z-C*inner ℝ (W z) (W z)
    rw [wz,inner_zero_left,mul_zero,sub_zero,real_inner_self_eq_norm_sq]
    change V u-C*‖Z u-Z z‖^2≤V z
    linarith
  have localW:∀ᶠ u in 𝓝 z,ContDiffAt ℝ 2 W u:=(ws.of_le (by simp)).eventually (by norm_num)
  have localV:∀ᶠ u in 𝓝 z,ContDiffAt ℝ 2 V u:=(vs.of_le (by simp)).eventually (by norm_num)
  have identity(v:ℂ): (fun u=>fderiv ℝ f u v)=ᶠ[𝓝 z]
      (fun u=>fderiv ℝ V u v-C*(2*inner ℝ (fderiv ℝ W u v) (W u))):=by
    filter_upwards [localW,localV] with u wu vu
    have dw:HasFDerivAt W (fderiv ℝ W u) u:=(wu.differentiableAt (by simp)).hasFDerivAt
    have dv:HasFDerivAt V (fderiv ℝ V u) u:=(vu.differentiableAt (by simp)).hasFDerivAt
    have df:HasFDerivAt f _ u:=dv.sub ((dw.inner ℝ dw).const_smul C)
    rw [df.fderiv]
    change fderiv ℝ V u v-C*(inner ℝ (W u) (fderiv ℝ W u v)+inner ℝ (fderiv ℝ W u v) (W u))=_
    rw [real_inner_comm (W u)];ring
  constructor
  · ext v
    have h:=(identity v).self_of_nhds
    change fderiv ℝ f z v=fderiv ℝ V z v-C*(2*inner ℝ (fderiv ℝ W z v) (W z)) at h
    rw [mx.fderiv_eq_zero,wz,inner_zero_right] at h
    simpa using h.symm
  · intro v
    have ha:ContDiffAt ℝ 1 (fun u=>fderiv ℝ W u v) z:=((ws.fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const)
    have hv:ContDiffAt ℝ 1 (fun u=>fderiv ℝ V u v) z:=((vs.fderiv_right (m:=1) (by simp)).clm_apply contDiffAt_const)
    have da:=(ha.differentiableAt (by simp)).hasFDerivAt
    have dw:=(ws.differentiableAt (by simp)).hasFDerivAt
    have dv:=(hv.differentiableAt (by simp)).hasFDerivAt
    have dh:=dv.sub (((da.inner ℝ dw).const_smul (2:ℝ)).const_smul C)
    have eq:=congrArg (fun A:ℂ→L[ℝ]ℝ=>A v) (identity v).fderiv_eq
    have e:fderiv ℝ (fun u=>fderiv ℝ V u v-C*(2*inner ℝ (fderiv ℝ W u v) (W u))) z= _:=dh.fderiv
    rw [e] at eq
    change fderiv ℝ (fun u=>fderiv ℝ f u v) z v=fderiv ℝ (fun u=>fderiv ℝ V u v) z v-
       C*(2*(inner ℝ (fderiv ℝ W z v) (fderiv ℝ W z v)+inner ℝ _ (W z))) at eq
    rw [wz,inner_zero_right,add_zero,real_inner_self_eq_norm_sq] at eq
    rw [parabolic_hessian_apply (fs.of_le (by simp)) v v,parabolic_hessian_apply (vs.of_le (by simp)) v v] at eq
    have wf:fderiv ℝ W z=fderiv ℝ Z z:=((zs.differentiableAt (by simp)).hasFDerivAt.sub_const (Z z)).fderiv
    rw [wf] at eq
    linarith [parabolic_local_maximum_hessian (fs.of_le (by simp)) mx v]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_quadratic_support_hessian
