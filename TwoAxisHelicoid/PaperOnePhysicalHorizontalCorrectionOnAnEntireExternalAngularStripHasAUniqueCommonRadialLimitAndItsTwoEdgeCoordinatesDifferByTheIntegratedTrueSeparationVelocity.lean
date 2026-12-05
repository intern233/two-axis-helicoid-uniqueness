import TwoAxisHelicoid.PaperRadiallyIntegrablePhysicalHorizontalConjugateCorrectionsHaveOneActualLimitAtInfinityAndTheSharpIntegratedBoundForEveryPairWithCommonLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
/-- Integration in the radial direction and across a fixed finite angular interval gives one common horizontal normalization at infinity on all rays. The sharper derivative-difference budget between the two edge rays controls their physical displacement at the initial radius. -/
theorem the_radial_limits_of_one_horizontal_correction_on_a_full_angular_strip_coincide_and_the_edge_displacement_is_controlled_solely_by_the_true_difference_velocity
    (f:ℝ→ℝ→ℂ){a b C D κ η:ℝ}(ab:a≤b)(cp:0≤C)(dp:0≤D)(kp:0<κ)(ep:0<η)
    (rad:∀s∈Icc a b,∀x,0≤x→DifferentiableAt ℝ (fun t=>f t s) x ∧ ‖deriv (fun t=>f t s) x‖≤C*Real.exp (-κ*x))
    (ang:∀x,0≤x→∀s∈Icc a b,DifferentiableAt ℝ (f x) s ∧ ‖deriv (f x) s‖≤C*Real.exp (-κ*x))
    (diff:∀x,0≤x→‖deriv (fun t=>f t a) x-deriv (fun t=>f t b) x‖≤D*Real.exp (-η*x)):
    (∃v:ℂ,∀s∈Icc a b,Tendsto (fun x=>f x s) atTop (𝓝 v) ∧ ∀x,0≤x→‖f x s-v‖≤C/κ*Real.exp (-κ*x)) ∧ ‖f 0 a-f 0 b‖≤D/η:=by
  have ra(s:ℝ)(hs:s∈Icc a b):∃v:ℂ,Tendsto (fun x=>f x s) atTop (𝓝 v) ∧∀x,0≤x→‖f x s-v‖≤C/κ*Real.exp (-κ*x):=by
    simpa only [sub_zero] using an_integrably_decaying_genuine_log_radial_horizontal_derivative_produces_an_actual_limit_and_the_integrated_exponential_remainder (fun t=>f t s) (a:=0) cp kp (fun x hx=>(rad s hs x hx).1) (fun x hx=>by simpa only [sub_zero] using (rad s hs x hx).2)
  have aI:a∈Icc a b:=⟨le_rfl,ab⟩
  have bI:b∈Icc a b:=⟨ab,le_rfl⟩
  obtain ⟨v,va,tail⟩:=ra a aI
  have decay:Tendsto (fun x:ℝ=>C*Real.exp (-κ*x)) atTop (𝓝 0):=by
    have high:Tendsto (fun x:ℝ=>κ*x) atTop atTop:=tendsto_id.const_mul_atTop kp
    have neg:Tendsto (fun x:ℝ=> -κ*x) atTop atBot:=by simpa only [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp high
    simpa only [Function.comp_def,mul_zero] using (tendsto_const_nhds (x:=C)).mul (Real.tendsto_exp_atBot.comp neg)
  have same(s:ℝ)(hs:s∈Icc a b):Tendsto (fun x=>f x s) atTop (𝓝 v) ∧∀x,0≤x→‖f x s-v‖≤C/κ*Real.exp (-κ*x):=by
    obtain ⟨y,ys,ty⟩:=ra s hs
    have chord:∀ᶠx:ℝ in atTop,‖f x s-f x a‖≤C*Real.exp (-κ*x)*‖s-a‖:=by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      exact (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (fun t ht=>(ang x hx t ht).1) (fun t ht=>(ang x hx t ht).2) aI hs
    have zz:Tendsto (fun x=>‖f x s-f x a‖) atTop (𝓝 0):=by
      apply squeeze_zero' (Eventually.of_forall fun x=>norm_nonneg _) chord
      simpa only [zero_mul] using decay.mul_const ‖s-a‖
    have eq:y=v:=sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique (ys.sub va).norm zz))
    simpa only [eq] using And.intro ys ty
  refine ⟨⟨v,same⟩,?_⟩
  apply two_true_horizontal_corrections_with_one_actual_radial_limit_differ_at_the_start_by_at_most_the_integrated_true_derivative_difference _ _ dp ep va (same b bI).1
  · intro x hx
    exact (rad a aI x hx).1.sub (rad b bI x hx).1
  · intro x hx
    simpa only [deriv_fun_sub (rad a aI x hx).1 (rad b bI x hx).1,sub_zero] using diff x hx
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_radial_limits_of_one_horizontal_correction_on_a_full_angular_strip_coincide_and_the_edge_displacement_is_controlled_solely_by_the_true_difference_velocity
