import TwoAxisHelicoid.SublinearSepSheetGradientEstimate
import TwoAxisHelicoid.UTSMinimalGraphGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem two_shallow_cartesian_minimal_sections_on_any_translated_disk_from_either_order_or_coincidence_have_center_gradient_difference_controlled_by_their_absolute_height_gap_without_any_sheet_count
    (f g:ℂ→ℝ)(x:ℂ){d:ℝ}(dp:0<d)
    (field:∀h∈({f,g}:Set (ℂ→ℝ)),∀z∈ball x d,ContDiffAt ℝ ∞ h z ∧ MinimalGraphEquation h z ∧ ‖utsMgGrad h z‖≤1/2)
    (ord:EqOn f g (ball x d) ∨ (∀z∈ball x d,f z<g z) ∨ (∀z∈ball x d,g z<f z)):
    ‖utsMgGrad g x-utsMgGrad f x‖≤ sublinearSepSheetGradientConstant*|g x-f x|/d:=by
  have xb:x∈ball x d:=mem_ball_self dp
  have normsq (h:ℂ→ℝ)(z:ℂ):‖utsMgGrad h z‖^2=sublinearSepGradSq h z:=by
    rw [Complex.sq_norm]
    change (fderiv ℝ h z 1)*(fderiv ℝ h z 1)+(fderiv ℝ h z I)*(fderiv ℝ h z I)=_
    dsimp only [sublinearSepGradSq];ring
  have bound(f g:ℂ→ℝ)(ff:∀z∈ball x d,ContDiffAt ℝ ∞ f z ∧ MinimalGraphEquation f z ∧ ‖utsMgGrad f z‖≤1/2)(gg:∀z∈ball x d,ContDiffAt ℝ ∞ g z ∧ MinimalGraphEquation g z ∧ ‖utsMgGrad g z‖≤1/2)(strict:∀z∈ball x d,f z<g z):
      ‖utsMgGrad g x-utsMgGrad f x‖≤ sublinearSepSheetGradientConstant*(g x-f x)/d:=by
    let tr(h:ℂ→ℝ)(z:ℂ):=h (z+x)
    have mem(z:ℂ)(hz:z∈ball (0:ℂ) d):z+x∈ball x d:=by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using hz
    have atT(h:ℂ→ℝ)(hh:∀z∈ball x d,ContDiffAt ℝ ∞ h z ∧ MinimalGraphEquation h z ∧ ‖utsMgGrad h z‖≤1/2)(z:ℂ)(hz:z∈ball (0:ℂ) d):
        ContDiffAt ℝ ∞ (tr h) z ∧ MinimalGraphEquation (tr h) z ∧ sublinearSepGradSq (tr h) z≤1/4:=by
      obtain ⟨sm,eq,sz⟩:=hh (z+x) (mem z hz)
      have slope(w:ℂ):graphSlope (tr h) w=fun z=>graphSlope h w (z+x):=by funext u;simp only [tr,graphSlope,fderiv_comp_add_right]
      have mn:MinimalGraphEquation (tr h) z:=by simpa only [MinimalGraphEquation,slope,fderiv_comp_add_right] using eq
      have sq:‖utsMgGrad h (z+x)‖^2≤1/4:=by nlinarith only [sq_le_sq₀ (norm_nonneg _) (by norm_num:0≤(1/2:ℝ)) |>.mpr sz]
      rw [normsq] at sq
      exact ⟨sm.comp z (contDiffAt_id.add contDiffAt_const),mn,by simpa only [tr,sublinearSepGradSq,fderiv_comp_add_right] using sq⟩
    have grad:=sublinear_sep_sheet_grad_estimate (tr f) (tr g) d dp (fun z hz=>⟨(atT f ff z hz).1,(atT g gg z hz).1,(atT f ff z hz).2.1,(atT g gg z hz).2.1,(atT f ff z hz).2.2,(atT g gg z hz).2.2,strict _ (mem z hz)⟩)
    have sf:(DifferentiableAt ℝ (tr f) 0):=((atT _ ff _ (mem_ball_self dp)).1).differentiableAt (by simp)
    have sg:(DifferentiableAt ℝ (tr g) 0):=((atT _ gg _ (mem_ball_self dp)).1).differentiableAt (by simp)
    rw [←normsq] at grad
    have comb:utsMgGrad (fun z=>tr g z-tr f z) 0=utsMgGrad g x-utsMgGrad f x:=by
      apply Complex.ext <;> simp only [utsMgGrad,fderiv_fun_sub sg sf,sub_apply,tr,fderiv_comp_add_right,zero_add,Complex.sub_re,Complex.sub_im]
    rw [comb] at grad
    change ‖_‖^2≤(sublinearSepSheetGradientConstant*(g (0+x)-f (0+x))/d)^2 at grad
    rw [zero_add] at grad
    exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg (mul_nonneg sublinearSepSheetGradientConstant_pos.le (sub_nonneg.mpr (strict x xb).le)) dp.le)).mp grad
  rcases ord with eq|fg|gf
  · have ee:f=ᶠ[𝓝 x] g:=Filter.mem_of_superset (ball_mem_nhds x dp) eq
    have same:utsMgGrad f x=utsMgGrad g x:=by simp only [utsMgGrad,ee.fderiv_eq]
    rw [same,sub_self,norm_zero,eq xb,sub_self,abs_zero,mul_zero,zero_div]
  · rw [abs_of_pos (sub_pos.mpr (fg _ xb))]
    exact bound _ _ (field _ (by simp)) (field _ (by simp)) fg
  · rw [norm_sub_rev,abs_sub_comm,abs_of_pos (sub_pos.mpr (gf _ xb))]
    exact bound _ _ (field _ (by simp)) (field _ (by simp)) gf
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_shallow_cartesian_minimal_sections_on_any_translated_disk_from_either_order_or_coincidence_have_center_gradient_difference_controlled_by_their_absolute_height_gap_without_any_sheet_count
