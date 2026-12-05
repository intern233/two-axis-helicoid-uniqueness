import TwoAxisHelicoid.PaperTheTrueHorizontalPrimitiveOnAPhysicalRadialStripHasUniformRelativePositionErrorAndExponentiallyDecayingFullTurnDisplacement
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex MeasureTheory
open scoped Interval
/-- Full-turn displacement of W is recovered by integrating the two actual
radial derivatives. No decay or boundedness of the full-turn displacement
on the interior of the annulus is assumed. -/
theorem sublinear_differences_of_the_true_radial_horizontal_derivatives_and_decaying_full_turn_gauss_difference_imply_a_length_independent_total_radial_seam_cost
    {T R M L E A:ℝ}(tp:0≤T)(rp:0<R)(mp:0≤M)(lp:0≤L)(ep:0≤E)(ap:0≤A)
    (G₀ G₁ W₀ W₁ V₀ V₁:ℝ→ℂ)(F₀ F₁:ℂ)
    (der:∀t∈Icc (0:ℝ) T,HasDerivAt W₀ (V₀ t) t ∧ HasDerivAt W₁ (V₁ t) t)
    (cts:∀u∈({G₀,G₁,W₀,W₁,V₀,V₁}:Set (ℝ→ℂ)),ContinuousOn u (Icc 0 T))
    (initial:‖W₁ 0-W₀ 0‖≤A*R)
    (field:∀t∈Icc (0:ℝ) T,let r:=R*Real.exp t
      ‖G₀ t‖≤M ∧ r/2≤‖W₀ t‖ ∧ r/2≤‖W₁ t‖ ∧ ‖V₀ t‖≤2*r ∧ ‖V₁ t‖≤2*r ∧
      ‖G₁ t-G₀ t‖≤L*Real.exp (-(3/4)*t) ∧ ‖V₁ t-V₀ t‖≤E*R*Real.exp (t/4))
    (law:F₁-F₀=(∫t in 0..T,G₁ t/W₁ t*V₁ t)-(∫t in 0..T,G₀ t/W₀ t*V₀ t)):
    ‖F₁-F₀‖≤(4*L+M*(2*E+8*(A+4*E)))/(3/4):=by
  have hG₀:=cts G₀ (by simp)
  have hG₁:=cts G₁ (by simp)
  have hW₀:=cts W₀ (by simp)
  have hW₁:=cts W₁ (by simp)
  have hV₀:=cts V₀ (by simp)
  have hV₁:=cts V₁ (by simp)
  have pos(t:ℝ):0<R*Real.exp t:=mul_pos rp (Real.exp_pos _)
  have nonzero(t:ℝ)(ht:t∈Icc (0:ℝ) T):W₀ t≠0 ∧ W₁ t≠0:=
    ⟨norm_pos_iff.mp ((half_pos (pos t)).trans_le (field t ht).2.1),norm_pos_iff.mp ((half_pos (pos t)).trans_le (field t ht).2.2.1)⟩
  refine a_uniformly_integrable_radial_seam_defect_bounds_the_angular_period_between_arbitrary_end_radii _ _ tp (by positivity) (by norm_num) ((hG₁.div hW₁ (fun t ht=>(nonzero t ht).2)).mul hV₁) ((hG₀.div hW₀ (fun t ht=>(nonzero t ht).1)).mul hV₀) law ?_
  intro x hx
  obtain ⟨size,lo₀,lo₁,up₀,up₁,gdiff,vdiff⟩:=field x hx
  have restrict:Icc (0:ℝ) x⊆Icc 0 T:=Icc_subset_Icc_right hx.2
  have diff:=the_radial_full_turn_displacement_of_a_physical_horizontal_primitive_decays_relative_to_radius_if_its_two_actual_radial_derivatives_differ_sublinearly rp ap ep hx.1 (fun t=>W₁ t-W₀ t) (fun t=>V₁ t-V₀ t) initial
    (fun t ht=>(der t (restrict ht)).2.sub (der t (restrict ht)).1) (((hV₁.sub hV₀).mono restrict).intervalIntegrable_of_Icc hx.1) (fun t ht=>(field t (restrict ht)).2.2.2.2.2.2)
  have eq:E*R*Real.exp (x/4)/(R*Real.exp x)=E*Real.exp (-(3/4)*x):=by
    rw [show -(3/4)*x=x/4-x by ring,Real.exp_sub];field_simp
  have vd:‖V₁ x-V₀ x‖/(R*Real.exp x)≤E*Real.exp (-(3/4)*x):=(div_le_div_of_nonneg_right vdiff (pos x).le).trans_eq eq
  have cost:=normalized_holomorphic_radial_form_difference_is_controlled_by_its_three_actual_full_turn_differences (pos x) mp size lo₀ lo₁ up₀ up₁ (g₁:=G₁ x)
  apply cost.trans
  rw [sub_zero]
  have d:2*‖V₁ x-V₀ x‖/(R*Real.exp x)+8*‖W₁ x-W₀ x‖/(R*Real.exp x)≤(2*E+8*(A+4*E))*Real.exp (-(3/4)*x):=by
    calc
      _=2*(‖V₁ x-V₀ x‖/(R*Real.exp x))+8*(‖W₁ x-W₀ x‖/(R*Real.exp x)):=by ring
      _≤2*(E*Real.exp (-(3/4)*x))+8*((A+4*E)*Real.exp (-(3/4)*x)):=add_le_add (mul_le_mul_of_nonneg_left vd (by norm_num)) (mul_le_mul_of_nonneg_left diff (by norm_num))
      _=_:=by ring
  have j:=mul_le_mul_of_nonneg_left d mp
  nlinarith only [gdiff,j]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sublinear_differences_of_the_true_radial_horizontal_derivatives_and_decaying_full_turn_gauss_difference_imply_a_length_independent_total_radial_seam_cost
