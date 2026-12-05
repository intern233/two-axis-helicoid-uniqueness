import TwoAxisHelicoid.PaperAnOrderedPairOfActualMinimalGraphsOnALogarithmicRectangleControlsConsecutiveSeparationUniformlyUpToItsOuterAngularCollar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff
theorem ordered_minimal_log_graphs_on_any_sufficiently_wide_tube_have_two_sided_relative_separation_growth_at_every_prescribed_small_exponential_rate {α:ℝ}(ap:0<α):
    ∃ρ>0,∀{f g:ℂ→ℝ}{U A:Set ℂ},CMLogSeparationPair f g U → Convex ℝ A →
    (∀c∈A,closedBall c ρ⊆U) → ∀z∈A,∀w∈A,
      g z-f z≤ minimalGraphSeparationHarnackConstant^2*Real.exp (α*‖z-w‖)*(g w-f w):=by
  let C:=minimalGraphSeparationHarnackConstant
  have c1:1≤C:=sector_harnack_constant_one_le
  have cp:0<C:=zero_lt_one.trans_le c1
  let ρ:=4*Real.log C/α+1
  have rp:0<ρ:=by have h:=Real.log_nonneg c1;dsimp only [ρ];positivity
  have rate:4*Real.log C/ρ≤α:=by
    apply (div_le_iff₀ rp).mpr
    dsimp only [ρ]
    field_simp
    nlinarith
  refine ⟨ρ,rp,?_⟩
  intro f g U A pair convex tube z za w wa
  let t:=‖z-w‖
  have tp:0≤t:=norm_nonneg _
  let j:=sectorHarnackSteps t ρ
  have steps:2*‖w-z‖<(j:ℝ)*ρ:=by rw [norm_sub_rev];exact (by linarith only [tp] : 2*t≤4*t) |>.trans_lt (sector_harnack_steps_spec (L:=t) rp)
  have comp:=sector_harnack_log_segment pair.isOpen pair.lowSmooth pair.highSmooth pair.lowMinimal pair.highMinimal pair.lowSlope pair.highSlope convex rp tube
    (fun c hc z hz=>pair.ordered z (tube c hc (ball_subset_closedBall hz))) za wa steps
  have q:=sector_harnack_steps_rpow (C:=C) (a:=1) (b:=Real.exp t) (Θ:=0) c1 zero_lt_one (Real.one_le_exp tp) (by norm_num) rp
  simp only [Real.log_one,Real.log_exp,sub_zero,add_zero,mul_zero,zero_div,Real.rpow_zero,mul_one,div_one] at q
  have upper:C^j≤C^2*Real.exp (α*t):=by
    apply q.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right rate tp])
  exact comp.trans (mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr (pair.ordered w (tube w wa (mem_closedBall_self rp.le))).le))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ordered_minimal_log_graphs_on_any_sufficiently_wide_tube_have_two_sided_relative_separation_growth_at_every_prescribed_small_exponential_rate
