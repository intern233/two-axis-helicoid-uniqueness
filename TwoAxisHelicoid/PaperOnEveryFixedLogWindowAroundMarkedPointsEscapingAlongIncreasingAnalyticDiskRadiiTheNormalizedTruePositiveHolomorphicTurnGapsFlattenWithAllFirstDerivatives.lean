import TwoAxisHelicoid.PaperAnActualPositiveTurnDifferenceHolomorphicOnADiskHasAngularAndRadialDerivativesBoundedByFourTimesItsCenterHeightGapDividedByTheLogarithmicRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Metric Topology
open scoped Topology
theorem on_any_fixed_translated_logarithmic_window_a_positive_holomorphic_turn_increment_with_bounded_normalized_center_value_becomes_constant_to_first_order_on_exhausting_disks
    {ι:Type*}{l:Filter ι}(D:ι→ℂ→ℂ)(a R:ι→ℝ)(rad:Tendsto R l atTop){C:ℝ}
    (good:∀ᶠ i in l,0<a i ∧ DifferentiableOn ℂ (D i) (ball 0 (R i)) ∧ (∀z∈ball 0 (R i),0<(D i z).re) ∧ (D i 0).re≤C*a i)
    {M:ℝ}(w:ι→ℂ)(compact:∀ᶠ i in l,‖w i‖ ≤ M):
    Tendsto (fun i=>(D i (w i)-D i 0)/(a i:ℂ)) l (𝓝 0) ∧ Tendsto (fun i=>deriv (D i) (w i)/(a i:ℂ)) l (𝓝 0):=by
  let m:=max M 1
  have mp:0 < m:=zero_lt_one.trans_le (le_max_right _ _)
  have bounds:∀ᶠ i in l, ‖(D i (w i)-D i 0)/(a i:ℂ)‖ ≤ (4*m*C)/(R i) ∧ ‖deriv (D i) (w i)/(a i:ℂ)‖ ≤ (16*C)/(R i):=by
    filter_upwards [good,compact,rad.eventually_gt_atTop (4*m)] with i hi wi large
    obtain ⟨ap,df,pos,base⟩:=hi
    have rp:0<R i:=by linarith
    have wm:‖w i‖ ≤ m:=wi.trans (le_max_left _ _)
    have half:dist (w i) 0 ≤ R i/2:=by rw [dist_zero_right];linarith
    have shift:=a_holomorphic_positive_real_increment_on_an_actual_disk_has_on_its_central_half_a_linear_complex_oscillation_bound_in_terms_of_its_own_marked_real_value (D i) rp df pos half
    rw [dist_zero_right] at shift
    have n0:0<(D i 0).re:=pos _ (mem_ball_self rp)
    have low:‖D i (w i)-D i 0‖*R i ≤ 4*‖w i‖*(D i 0).re:=(le_div_iff₀ rp).mp shift
    have growth:‖D i (w i)-D i 0‖ ≤ (D i 0).re:=by
      apply shift.trans
      apply (div_le_iff₀ rp).mpr
      nlinarith [mul_le_mul_of_nonneg_right (show 4*‖w i‖ ≤ R i by linarith) n0.le]
    have real:(D i (w i)).re ≤ 2*(D i 0).re:=by
      have v:=Complex.re_le_norm (D i (w i)-D i 0)
      rw [Complex.sub_re] at v
      linarith
    have inside:ball (w i) (R i/2)⊆ball 0 (R i):=fun z hz=>by
      have tr:=dist_triangle z (w i) 0
      have H:dist z (w i)<R i/2:=hz
      exact lt_of_le_of_lt tr (by linarith)
    have der:=the_full_complex_derivative_of_a_positive_holomorphic_turn_difference_on_a_logarithmic_disk_is_bounded_by_four_times_its_center_real_gap_divided_by_radius (D i) (half_pos rp) (df.mono inside) (fun z hz=>pos z (inside hz))
    rw [norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap]
    constructor
    · apply (div_le_div_iff₀ ap rp).mpr
      calc ‖D i (w i)-D i 0‖*R i≤4*‖w i‖*(D i 0).re:=low
        _≤4*m*(C*a i):=mul_le_mul (mul_le_mul_of_nonneg_left wm (by norm_num)) base n0.le (by positivity)
        _=(4*m*C)*a i:=by ring
    · apply (div_le_div_iff₀ ap rp).mpr
      have s:‖deriv (D i) (w i)‖*(R i/2) ≤ 4*(D i (w i)).re:=(le_div_iff₀ (half_pos rp)).mp der
      nlinarith only [s,real,base]
  have inv:Tendsto (fun i=>(R i)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp rad
  have vanish(c:ℝ):Tendsto (fun i=>c/R i) l (𝓝 0):=by simpa [div_eq_mul_inv] using inv.const_mul c
  exact ⟨squeeze_zero_norm' (bounds.mono fun i hi=>hi.1) (vanish _),squeeze_zero_norm' (bounds.mono fun i hi=>hi.2) (vanish _)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_any_fixed_translated_logarithmic_window_a_positive_holomorphic_turn_increment_with_bounded_normalized_center_value_becomes_constant_to_first_order_on_exhausting_disks
