import TwoAxisHelicoid.PaperTheTrueCartesianSlopeDifferenceOfTwoSmallSlopePhysicalGraphsOnAUnitLogDiskIsBoundedLinearlyByTheirPositivePhysicalSeparationDividedByTheActualHorizontalRadius
import TwoAxisHelicoid.PaperAllRelativePositiveHeightAndFullTurnSeparationRatiosAlongEveryOutgoingRayInTheNarrowerSignedDomainObeyUniformTwoSidedGrowthAtAnyPrescribedSmallPower
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff
theorem on_a_signed_domain_the_genuine_cartesian_slope_and_its_actual_full_turn_difference_decay_at_three_quarters_rate_relative_to_the_separate_initial_height_and_separation
    {L k τ R K X₀:ℝ}(lp:0<L)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(rp:0<R)(kp:0≤K)(period:Complex.exp ((k:ℂ)*I)=1)
    (h:ℂ→ℝ):
    let U:=primarySignedAngularDomain L k
    let g(z:ℂ):=h z/R
    let f(z:ℂ):=g (z+k • I)
    let p:=materialCartesianSlopeOfLogHeight h R
    CMLogSeparationPair f g U → CMLogSeparationPair (fun _=>0) g U →
    (∀a∈({f,g}:Set (ℂ→ℝ)),∀z∈U,X₀<z.re → ContDiffAt ℝ ∞ a z ∧ coordinateMeanCurvature (logarithmicGraph a) z=0 ∧
        ∀d:ℂ,|fderiv ℝ a z d|≤K*a z*‖d‖) →
    ∃X≥(2:ℝ),∃C>0,∀z:ℂ,X<z.re → -(z.re^2/(640*L^2))<τ*z.im → ∀t≥(0:ℝ),
      let w:=z+(t:ℂ)
      ‖p w‖≤(C*g z/Real.exp z.re)*Real.exp (-(3/4)*t) ∧
      ‖p w-p (w+k • I)‖≤(C*(g z-f z)/Real.exp z.re)*Real.exp (-(3/4)*t):=by
  intro U g f p pair pos jet
  let C₀:=minimalGraphSeparationHarnackConstant^2
  let C₁:=2*(K+sublinearSepSheetGradientConstant)
  have cs:=sublinearSepSheetGradientConstant_pos
  have cp:0<C₁:=by dsimp [C₁];linarith
  have c0:0<C₀:=sq_pos_of_pos (zero_lt_one.trans_le sector_harnack_constant_one_le)
  obtain ⟨X₁,_,buf⟩:=every_fixed_width_neighborhood_of_the_entire_outgoing_radial_ray_in_a_narrower_signed_quadratic_domain_lies_in_the_full_signed_domain_above_a_uniform_log_radius lp sg tk 1 zero_le_one
  obtain ⟨X₂,x2,har⟩:=in_a_signed_quadratic_log_domain_every_ordered_minimal_pair_has_relative_separation_growing_at_most_at_any_prescribed_small_power_along_every_full_outgoing_ray_of_a_narrower_domain lp sg tk (by norm_num:0<(1/4:ℝ))
  let X:=max (max X₁ X₂) (X₀+1)
  refine ⟨X,x2.trans ((le_max_right _ _).trans (le_max_left _ _)),C₁*C₀,mul_pos cp c0,?_⟩
  intro z zx zy t tp w
  have near:=buf z (((le_max_left _ _).trans (le_max_left _ _)).trans_lt zx) zy t tp
  have start:X₂<z.re:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt zx
  have inside(q:ℂ)(hq:q∈ball w 1):q∈U ∧ X₀<q.re:=by
    have b:|q.re-(z.re+t)|≤1:=by simpa [w] using (Complex.abs_re_le_norm (q-w)).trans (mem_ball_iff_norm.mp hq).le
    have d:X₀+1<z.re:=(le_max_right _ _).trans_lt zx
    exact ⟨near (ball_subset_closedBall hq),by linarith only [(abs_le.mp b).1,d,tp]⟩
  have center:=inside w (mem_ball_self zero_lt_one)
  have hh:=jet g (by simp) w center.1 center.2
  have hf:=jet f (by simp) w center.1 center.2
  have wpos:=pos.ordered w center.1
  have gap:=pair.ordered w center.1
  have hgrad:=a_linear_normalized_log_height_gradient_bound_gives_a_true_cartesian_slope_bound_at_the_actual_horizontal_radius h rp kp w (hh.1.differentiableAt (by simp)) wpos.le hh.2.2
  have diff:=the_two_genuine_cartesian_slopes_on_an_ordered_unit_log_disk_differ_by_at_most_a_universal_constant_times_the_normalized_center_separation_divided_by_its_exponential_radius (fun s=>h (s+k • I)) h rp w (by
    intro a ha q hq
    obtain ⟨qu,qx⟩:=inside q hq
    obtain ⟨sm,mean,_⟩:=jet a ha q qu qx
    refine ⟨sm,mean,?_⟩
    change (fderiv ℝ a q 1)^2+(fderiv ℝ a q I)^2≤_
    change a∈({f,g}:Set (ℂ→ℝ)) at ha
    rcases Set.mem_insert_iff.mp ha with rfl|e
    · exact pair.lowSlope q qu
    · rw [Set.mem_singleton_iff.mp e];exact pair.highSlope q qu) (fun q hq=>pair.ordered q (inside q hq).1)
  have sw: w+k • I∈U:=primarySignedAngularDomain_turn (by intro e;rw [e,div_zero] at tk;exact lt_irrefl _ tk) center.1
  have sr:w.re=(w+k • I).re:=by simp
  have dh:DifferentiableAt ℝ h (w+k • I):=by
    have sh:=(jet g (by simp) _ sw (sr ▸ center.2)).1.differentiableAt (by simp)
    have eq:(fun z=>h z/R*R)=h:=funext fun z=>div_mul_cancel₀ _ rp.ne'
    exact eq ▸ sh.mul_const R
  rw [the_genuine_material_cartesian_slope_of_an_integral_turn_translate_is_the_slope_at_the_translated_point rp period w dh] at diff
  have grow(hh h0:ℝ)(nn:0≤hh)(estimate:hh≤C₀*Real.exp ((1/4)*t)*h0)(a:ℝ)(ca:a≤C₁):
      a*hh/Real.exp w.re≤((C₁*C₀)*h0/Real.exp z.re)*Real.exp (-(3/4)*t):=by
    have re:w.re=z.re+t:=by simp [w]
    calc
      a*hh/Real.exp w.re≤C₁*(C₀*Real.exp ((1/4)*t)*h0)/Real.exp w.re:=
        div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right ca nn).trans (mul_le_mul_of_nonneg_left estimate cp.le)) (Real.exp_pos _).le
      _=_:=by rw [re,Real.exp_add,show Real.exp (-(3/4)*t)=Real.exp ((1/4)*t)/Real.exp t by rw [←Real.exp_sub];congr 1;ring];ring
  refine ⟨hgrad.trans (grow _ _ wpos.le (by simpa only [sub_zero] using (har pos z start zy t tp).1) _ (by dsimp [C₁];linarith)),diff.trans (grow _ _ (sub_nonneg.mpr gap.le) (har pair z start zy t tp).1 _ (by dsimp [C₁];linarith))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_signed_domain_the_genuine_cartesian_slope_and_its_actual_full_turn_difference_decay_at_three_quarters_rate_relative_to_the_separate_initial_height_and_separation
