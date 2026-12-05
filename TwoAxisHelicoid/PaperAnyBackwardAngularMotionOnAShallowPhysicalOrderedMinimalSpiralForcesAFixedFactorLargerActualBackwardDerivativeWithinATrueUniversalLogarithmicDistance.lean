import TwoAxisHelicoid.PaperTheActualSignedAngularDerivativeOfEveryShallowPhysicalMinimalLogarithmicGraphSatisfiesTheScaleInvariantInteriorHarnackBoundAboveEveryLocalFloor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
def actualAngularReversalFactor:ℝ:=1+1/(2*max (1:ℝ) minimalGraphSeparationHarnackConstant)
theorem actualAngularReversalFactor_gt_one:1<actualAngularReversalFactor:=by
  have p:0< max (1:ℝ) minimalGraphSeparationHarnackConstant:=zero_lt_one.trans_le (le_max_left _ _)
  unfold actualAngularReversalFactor
  exact lt_add_of_pos_right _ (one_div_pos.mpr (mul_pos (by norm_num) p))
/-- Strictly increasing net height on one complete physical turn forces a positive true angular derivative somewhere on that turn. -/
theorem one_strictly_ordered_actual_angular_turn_in_any_smooth_graph_contains_a_point_of_strictly_forward_angular_velocity
    (h:ℂ→ℝ)(z:ℂ)(s:ℝ)(smooth:∀t∈Icc (0:ℝ) (2*Real.pi),DifferentiableAt ℝ h (z+t • (s • I)))
    (inc:h z<h (z+(2*Real.pi) • (s • I))):
    ∃t∈Ioo (0:ℝ) (2*Real.pi),0<fderiv ℝ h (z+t • (s • I)) (s • I):=by
  let H(t:ℝ):=h (z+t • (s • I))
  let A(t:ℝ):=fderiv ℝ h (z+t • (s • I)) (s • I)
  have p:0<2*Real.pi:=by positivity
  have df(t:ℝ)(ht:t∈Icc (0:ℝ) (2*Real.pi)):HasDerivAt H (A t) t:=along_each_true_logarithmic_angular_line_the_height_has_its_exact_directional_derivative h z _ t (smooth t ht)
  obtain ⟨t,ht,eq⟩:=exists_hasDerivAt_eq_slope H A p (fun u hu=>(df u hu).continuousAt.continuousWithinAt) (fun u hu=>df u (Ioo_subset_Icc_self hu))
  have step:0<H (2*Real.pi)-H 0:=by simpa only [H,zero_smul,add_zero,sub_pos] using inc
  exact ⟨t,ht,(div_pos step (sub_pos.mpr p)).trans_eq eq.symm⟩
theorem one_backward_angular_velocity_on_a_genuine_ordered_shallow_minimal_sheet_forces_a_strictly_larger_backward_velocity_within_a_universal_true_logarithmic_distance
    (h:ℂ→ℝ)(z:ℂ)(s:ℝ)(su:|s|=1)
    (field:∀q∈ball z 32,ContDiffAt ℝ 2 h q ∧ coordinateMeanCurvature (logarithmicGraph h) q=0 ∧ sublinearSepGradSq h q≤Real.exp (2*q.re)/4)
    (turn:h z<h (z+(2*Real.pi) • (s • I))){e:ℝ}(ep:0<e)(back:fderiv ℝ h z (s • I)≤ -e):
    ∃w∈ball z 32,fderiv ℝ h w (s • I)< -(actualAngularReversalFactor*e):=by
  let d:=s • I
  let A(q:ℂ):=fderiv ℝ h q d
  let C:=max (1:ℝ) minimalGraphSeparationHarnackConstant
  have cp:0<C:=zero_lt_one.trans_le (le_max_left _ _)
  have dn:‖d‖=1:=by simp only [d,norm_smul,Real.norm_eq_abs,su,Complex.norm_I,mul_one]
  have near(t:ℝ)(ht:t∈Icc (0:ℝ) (2*Real.pi)):z+t • d∈ball z (16/2:ℝ):=by
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,dn,mul_one]
    linarith only [ht.2,Real.pi_lt_four]
  obtain ⟨t,ht,positive⟩:=one_strictly_ordered_actual_angular_turn_in_any_smooth_graph_contains_a_point_of_strictly_forward_angular_velocity h z s (fun t ht=>(field _ (ball_subset_ball (by norm_num : (16/2:ℝ)≤32) (near t ht))).1.differentiableAt (by norm_num)) turn
  by_contra! no
  let b:= -(actualAngularReversalFactor*e)
  have floor(q:ℂ)(hq:q∈ball z (2*16:ℝ)):b≤A q:=no q (by norm_num at hq;exact hq)
  have comp:=the_signed_angular_derivative_of_a_genuine_shallow_physical_minimal_log_graph_satisfies_the_universal_scale_independent_harnack_inequality_above_any_weak_lower_bound h z (by norm_num : (0:ℝ)<16) s su b (by norm_num;exact field) floor (near t (Ioo_subset_Icc_self ht)) (mem_ball_self (by norm_num))
  change A (z+t • d)-b≤ minimalGraphSeparationHarnackConstant*(A z-b) at comp
  have az:0≤A z-b:=sub_nonneg.mpr (floor z (mem_ball_self (by norm_num)))
  have bound:A (z+t • d)-b≤ C*(-e-b):=comp.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) az).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right back b) cp.le))
  have pay:C*(-e-b)=e/2:=by dsimp only [b,actualAngularReversalFactor];change C * (-e - -((1+1/(2*C))*e))=e/2;field_simp;ring
  rw [pay] at bound
  have eq:0<A (z+t • d):=positive
  have fee:e<actualAngularReversalFactor*e:=by simpa only [one_mul] using (mul_lt_mul_of_pos_right actualAngularReversalFactor_gt_one ep)
  dsimp only [b] at bound
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_backward_angular_velocity_on_a_genuine_ordered_shallow_minimal_sheet_forces_a_strictly_larger_backward_velocity_within_a_universal_true_logarithmic_distance
