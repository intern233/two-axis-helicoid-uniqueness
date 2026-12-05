import TwoAxisHelicoid.PaperOnEveryFixedLogWindowAroundMarkedPointsEscapingAlongIncreasingAnalyticDiskRadiiTheNormalizedTruePositiveHolomorphicTurnGapsFlattenWithAllFirstDerivatives
import TwoAxisHelicoid.PaperTheExactAngularDerivativeOfAGenuineHolomorphicHeightTakesItsActualFullTurnAverageAtAnInteriorAngleAndItsOneTurnDifferenceIsTheAngularDerivativeOfTheTrueGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Metric Topology
open scoped Topology
theorem for_genuine_holomorphic_height_companions_with_positive_turn_gap_on_exhausting_log_disks_the_normalized_actual_angular_deficit_has_vanishing_shift_and_a_moving_zero_on_each_turn
    {ι:Type*}{l:Filter ι}(F:ι→ℂ→ℂ)(a R:ι→ℝ)(rad:Tendsto R l atTop){C:ℝ}
    (good:∀ᶠ i in l,0<a i ∧ DifferentiableOn ℂ (F i) (ball 0 (R i+2*Real.pi+1)) ∧
       (∀z∈ball 0 (R i),0<(actualComplexFullTurnGap (F i) z).re) ∧ (actualComplexFullTurnGap (F i) 0).re≤C*a i):
    let u(i:ι)(z:ℂ):=actualSignedAngularHeightDeficit (F i) z/a i
    (∀z:ℂ,Tendsto (fun i=>u i (z+2*Real.pi*I)-u i z) l (𝓝 0)) ∧
    ∀x:ℝ,∃t:ι→ℝ,(∀ᶠ i in l,t i∈Icc 0 (2*Real.pi)) ∧ Tendsto (fun i=>u i ((x:ℂ)+(t i:ℂ)*I)) l (𝓝 0):=by
  classical
  intro u
  let p:ℝ:=2*Real.pi
  have pp:0<p:=by dsimp [p];positivity
  let G(i:ι):=actualComplexFullTurnGap (F i)
  have src:∀ᶠ i in l,0<a i ∧ DifferentiableOn ℂ (G i) (ball 0 (R i)) ∧ (∀z∈ball 0 (R i),0<(G i z).re) ∧ (G i 0).re≤C*a i:=by
    filter_upwards [good] with i data
    refine ⟨data.1,?_,data.2.2⟩
    intro z hz
    have h:=mem_ball_zero_iff.mp hz
    have z₁:z∈ball (0:ℂ) (R i+2*Real.pi+1):=mem_ball_zero_iff.mpr (by linarith only [h,Real.pi_pos])
    have ns:‖2*(Real.pi:ℂ)*I‖=p:=by simp [p]
    have zs:z+2*Real.pi*I∈ball (0:ℂ) (R i+2*Real.pi+1):=mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by rw [ns];linarith only [h,show p=2*Real.pi from rfl]))
    have ds:DifferentiableAt ℂ (fun w:ℂ=>F i (w+2*Real.pi*I)) z:=(differentiableAt_comp_add_right _).mpr ((data.2.1 _ zs).differentiableAt (isOpen_ball.mem_nhds zs))
    exact (ds.sub ((data.2.1 _ z₁).differentiableAt (isOpen_ball.mem_nhds z₁))).differentiableWithinAt
  have near(w:ι→ℂ){M:ℝ}(compact:∀ᶠ i in l,‖w i‖≤M):
      Tendsto (fun i=>((G i (w i)).re-(G i 0).re)/a i) l (𝓝 0) ∧ Tendsto (fun i=>actualAngularHeightDerivative (G i) (w i)/a i) l (𝓝 0):=by
    obtain ⟨osc,grad⟩:=on_any_fixed_translated_logarithmic_window_a_positive_holomorphic_turn_increment_with_bounded_normalized_center_value_becomes_constant_to_first_order_on_exhausting_disks G a R rad src w compact
    refine ⟨?_,?_⟩
    · simpa only [Function.comp_def,Complex.div_ofReal_re,Complex.sub_re,Complex.zero_re] using (Complex.continuous_re.continuousAt.tendsto.comp osc)
    · have law:=Complex.continuous_re.continuousAt.tendsto.comp (grad.mul_const I)
      simpa only [Function.comp_def,zero_mul,Complex.zero_re,div_mul_eq_mul_div,actualAngularHeightDerivative,Complex.div_ofReal_re] using law
  have strip(z:ℂ):∀ᶠ i in l,∀t∈Icc (0:ℝ) p,DifferentiableAt ℂ (F i) (z+(t:ℂ)*I):=by
    filter_upwards [good,rad.eventually_gt_atTop ‖z‖] with i hi wide t ht
    have w:z+(t:ℂ)*I∈ball (0:ℂ) (R i+2*Real.pi+1):=by
      apply mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt _)
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg ht.1]
      linarith only [ht.2,wide,show p=2*Real.pi from rfl]
    exact (hi.2.1 _ w).differentiableAt (isOpen_ball.mem_nhds w)
  constructor
  · intro z
    have s:=near (fun _=>z+2*Real.pi*I) (Eventually.of_forall (fun _=>le_rfl))
    have b:=near (fun _=>z) (Eventually.of_forall (fun _=>le_rfl))
    have lim:=b.2.sub ((s.1.sub b.1).div_const p)
    simp only [sub_zero,zero_div] at lim
    apply lim.congr'
    filter_upwards [strip z] with i hi
    have dup:=(at_each_actual_full_turn_of_a_holomorphic_height_an_interior_angular_derivative_equals_its_true_mean_and_the_angular_derivative_changes_by_the_real_full_turn_gap_differential (F i) z hi).2
    dsimp only [u,actualSignedAngularHeightDeficit,G,p]
    rw [←dup]
    ring
  · intro x
    have available(i:ι):∃t:ℝ,t∈Icc 0 p ∧ ((∀s∈Icc (0:ℝ) p,DifferentiableAt ℂ (F i) ((x:ℂ)+(s:ℂ)*I)) → actualAngularHeightDerivative (F i) ((x:ℂ)+(t:ℂ)*I)=(G i (x:ℂ)).re/p):=by
      by_cases goodi:∀s∈Icc (0:ℝ) p,DifferentiableAt ℂ (F i) ((x:ℂ)+(s:ℂ)*I)
      · obtain ⟨t,ht,hit⟩:=(at_each_actual_full_turn_of_a_holomorphic_height_an_interior_angular_derivative_equals_its_true_mean_and_the_angular_derivative_changes_by_the_real_full_turn_gap_differential (F i) (x:ℂ) goodi).1
        exact ⟨t,Ioo_subset_Icc_self ht,fun _=>hit⟩
      · exact ⟨0,left_mem_Icc.mpr pp.le,fun h=>False.elim (goodi h)⟩
    choose t range atturn using available
    refine ⟨t,.of_forall range,?_⟩
    let w(i:ι):ℂ:=(x:ℂ)+(t i:ℂ)*I
    have wb(i:ι):‖w i‖ ≤ ‖(x:ℂ)‖+p:=by
      apply (norm_add_le _ _).trans
      simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (range i).1]
      exact add_le_add le_rfl (range i).2
    have s:=near w (.of_forall wb)
    have b:=near (fun _=>(x:ℂ)) (Eventually.of_forall (fun _=>le_rfl))
    have lim:=(b.1.sub s.1).div_const p
    simp only [sub_zero,zero_div] at lim
    apply lim.congr'
    filter_upwards [strip (x:ℂ)] with i hi
    dsimp only [u,actualSignedAngularHeightDeficit]
    rw [atturn i hi]
    dsimp only [w,G,p]
    ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_genuine_holomorphic_height_companions_with_positive_turn_gap_on_exhausting_log_disks_the_normalized_actual_angular_deficit_has_vanishing_shift_and_a_moving_zero_on_each_turn
