import TwoAxisHelicoid.PaperEveryTrueAngularRotationAndVerticalTranslationOfOneShallowLogarithmicMinimalGraphPreservesItsPhysicalSlopeBoundAndExactNonlinearFluxEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem along_each_true_logarithmic_angular_line_the_height_has_its_exact_directional_derivative
    (h:ℂ→ℝ)(z d:ℂ)(t:ℝ)(sm:DifferentiableAt ℝ h (z+t • d)):
    HasDerivAt (fun s:ℝ=>h (z+s • d)) (fderiv ℝ h (z+t • d) d) t:=by
  have path:HasDerivAt (fun s:ℝ=>z+s • d) d t:=by simpa using ((hasDerivAt_id' t).smul_const d).const_add z
  exact sm.hasFDerivAt.comp_hasDerivAt t path
theorem on_a_true_small_slope_minimal_logarithmic_graph_every_positive_signed_angular_increment_above_a_local_linear_floor_obeys_the_same_scale_independent_harnack_bound
    (h:ℂ→ℝ)(a:ℂ){r:ℝ}(rp:0<r)(s:ℝ)(su:|s|=1)(b:ℝ)
    (field:∀z∈ball a (2*r),ContDiffAt ℝ 2 h z ∧ SublinearSepLogMinimal h z ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4)
    (floor:∀z∈ball a (2*r),b<fderiv ℝ h z (s • I))
    {τ:ℝ}(tp:0<τ)(ts:τ<r/2){x w:ℂ}(hx:x∈ball a (r/2))(hw:w∈ball a (r/2)):
    (h (x+τ • (s • I))-h x)/τ-b ≤ minimalGraphSeparationHarnackConstant*((h (w+τ • (s • I))-h w)/τ-b):=by
  let U:=ball a (3*r/2)
  let d:=s • I
  let g(z:ℂ):ℝ:=h (z+τ • d)-τ*b
  have ud:‖d‖=1:=by simp only [d,norm_smul,Real.norm_eq_abs,su,Complex.norm_I,mul_one]
  have reach(z:ℂ)(hz:z∈U)(t:ℝ)(ht:t∈Icc (0:ℝ) τ):z+t • d∈ball a (2*r):=by
    have tri:=norm_add_le (z-a) (t • d)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,ud,mul_one] at tri
    rw [mem_ball_iff_norm] at hz ⊢
    rw [show z+t • d-a=(z-a)+t • d by abel]
    linarith only [tri,hz,ht.2,ts]
  have sub:U⊆ball a (2*r):=ball_subset_ball (by linarith)
  have fld(z:ℂ)(hz:z∈U):ContDiffAt ℝ 2 g z ∧ SublinearSepLogMinimal g z ∧ sublinearSepGradSq g z≤Real.exp (2*z.re)/4:=by
    have T:=all_angular_offsets_and_vertical_translations_preserve_the_exact_logarithmic_minimal_graph_jets_and_true_cartesian_gradient_bound h (τ*s) (-(τ*b)) z (by simpa only [mul_smul,d] using field (z+τ • d) (reach z hz τ (right_mem_Icc.mpr tp.le)))
    simpa only [g,d,sub_eq_add_neg,mul_smul] using T
  have sep(z:ℂ)(hz:z∈ball a r):h z<g z:=by
    have zu:z∈U:=ball_subset_ball (by linarith : r≤3*r/2) hz
    let H(t:ℝ):=h (z+t • d)
    let A(t:ℝ):=fderiv ℝ h (z+t • d) d
    have df(t:ℝ)(ht:t∈Icc (0:ℝ) τ):HasDerivAt H (A t) t:=along_each_true_logarithmic_angular_line_the_height_has_its_exact_directional_derivative h z d t ((field _ (reach z zu t ht)).1.differentiableAt (by norm_num))
    obtain ⟨t,tr,eq⟩:=exists_hasDerivAt_eq_slope H A tp (fun t ht=>(df t ht).continuousAt.continuousWithinAt) (fun t ht=>df t (Ioo_subset_Icc_self ht))
    have lower:=floor _ (reach z zu t (Ioo_subset_Icc_self tr))
    have lr:b<(H τ-H 0)/τ:=by simpa only [sub_zero] using (show b<A t from lower).trans_eq eq
    have gt:τ*b<H τ-H 0:=mul_comm τ b ▸ (lt_div_iff₀ tp).mp lr
    simp only [H,zero_smul,add_zero] at gt
    change h z<h (z+τ • d)-τ*b
    linarith
  have estimate:=sector_harnack_log_ball (u₁:=h) (u₂:=g) (U:=U) isOpen_ball (fun z hz=>(field z (sub hz)).1) (fun z hz=>(fld z hz).1) (fun z hz=>(field z (sub hz)).2.1) (fun z hz=>(fld z hz).2.1) (fun z hz=>(field z (sub hz)).2.2) (fun z hz=>(fld z hz).2.2) rp (closedBall_subset_ball (by linarith)) sep hx hw
  change h (x+τ • d)-τ*b-h x≤ minimalGraphSeparationHarnackConstant*(h (w+τ • d)-τ*b-h w) at estimate
  field_simp [tp.ne']
  nlinarith only [estimate]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_true_small_slope_minimal_logarithmic_graph_every_positive_signed_angular_increment_above_a_local_linear_floor_obeys_the_same_scale_independent_harnack_bound
