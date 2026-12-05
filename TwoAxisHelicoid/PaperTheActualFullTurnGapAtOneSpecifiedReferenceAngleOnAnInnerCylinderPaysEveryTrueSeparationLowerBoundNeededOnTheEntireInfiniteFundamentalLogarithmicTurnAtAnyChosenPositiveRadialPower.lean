import TwoAxisHelicoid.PaperOnEverySufficientlyWideLogarithmicTubeTheRelativeSeparationOfTwoOrderedPhysicalMinimalGraphsGrowsByAtMostAnyPrescribedSmallPowerOfThePhysicalRadiusRatio
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem one_reference_separation_on_the_inner_cylinder_at_one_angle_controls_the_whole_ordered_true_separation_from_below_on_an_infinite_buffered_fundamental_turn_at_any_prescribed_radial_power
    {β:ℝ}(bp:0<β):∃ρ C:ℝ,0<ρ ∧ 0<C ∧ ∀(f g:ℂ→ℝ)(U:Set ℂ)(r y:ℝ),
    let T:=2*Real.pi
    let K:={z:ℂ|r≤z.re ∧ z.im∈Icc y (y+T)}
    let q:ℂ:=⟨r,y⟩
    CMLogSeparationPair f g U → (∀z∈K,closedBall z ρ⊆U) →
    ∀z∈K,(C*(g q-f q))*Real.exp (-β*(z.re-r))≤g z-f z:=by
  obtain ⟨ρ,rp,budget⟩:=ordered_minimal_log_graphs_on_any_sufficiently_wide_tube_have_two_sided_relative_separation_growth_at_every_prescribed_small_exponential_rate bp
  let T:=2*Real.pi
  let B:=minimalGraphSeparationHarnackConstant^2
  have bn:0<B:=sq_pos_of_pos (zero_lt_one.trans_le sector_harnack_constant_one_le)
  let C:=Real.exp (-β*T)/B
  refine ⟨ρ,C,rp,div_pos (Real.exp_pos _) bn,?_⟩
  intro f g U r y _ K q pair tube z hz
  have tp:0<T:=by dsimp only [T];positivity
  have cv:Convex ℝ K:=by
    intro u hu v hv a b ha hb sum
    obtain ⟨ur,ub,ut⟩:=hu
    obtain ⟨vr,vb,vt⟩:=hv
    change r≤(a • u+b • v).re ∧ y≤(a • u+b • v).im ∧ (a • u+b • v).im≤y+T
    have re (t:ℝ)(w:ℂ):(t • w).re=t*w.re:=Complex.reCLM.map_smul t w
    have im (t:ℝ)(w:ℂ):(t • w).im=t*w.im:=Complex.imCLM.map_smul t w
    simp only [Complex.add_re,Complex.add_im,re,im]
    change u.im≤y+T at ut
    change v.im≤y+T at vt
    refine ⟨?_,?_,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left ur ha,mul_le_mul_of_nonneg_left vr hb,congrArg (·*r) sum]
    · nlinarith only [mul_le_mul_of_nonneg_left ub ha,mul_le_mul_of_nonneg_left vb hb,congrArg (·*y) sum]
    · nlinarith only [mul_le_mul_of_nonneg_left ut ha,mul_le_mul_of_nonneg_left vt hb,congrArg (·*(y+T)) sum]
  have base:q∈K:=⟨le_rfl,le_rfl,by change y≤y+T;linarith⟩
  have bd:=budget pair cv tube q base z hz
  have dr:r≤z.re:=hz.1
  have ai:z.im∈Icc y (y+T):=hz.2
  have dist:‖q-z‖≤(z.re-r)+T:=by
    have split:‖z-q‖≤|((z-q).re)|+|((z-q).im)|:=by
      calc ‖z-q‖=‖((z-q).re:ℂ)+((z-q).im:ℂ)*I‖:=by rw [Complex.re_add_im]
           _≤‖((z-q).re:ℂ)‖+‖((z-q).im:ℂ)*I‖:=norm_add_le _ _
           _=_:=by simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [norm_sub_rev]
    change ‖z-q‖≤_
    simp only [Complex.sub_re,Complex.sub_im,show q.re=r from rfl,show q.im=y from rfl,abs_of_nonneg (sub_nonneg.mpr dr),abs_of_nonneg (sub_nonneg.mpr ai.1)] at split
    linarith only [split,ai.2]
  have positive:0<g z-f z:=sub_pos.mpr (pair.ordered _ (tube z hz (mem_closedBall_self rp.le)))
  have bound:g q-f q≤B*Real.exp (β*((z.re-r)+T))*(g z-f z):=bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left dist bp.le)) bn.le) positive.le)
  have final:=mul_le_mul_of_nonneg_right bound (show 0≤C*Real.exp (-β*(z.re-r)) from mul_nonneg (div_pos (Real.exp_pos _) bn).le (Real.exp_pos _).le)
  have price: B*Real.exp (β*((z.re-r)+T))*(C*Real.exp (-β*(z.re-r)))=1:=by
    dsimp only [C]
    calc _=(B/B)*(Real.exp (β*((z.re-r)+T))*Real.exp (-β*T)*Real.exp (-β*(z.re-r))):=by ring
         _=_:=by rw [div_self bn.ne',one_mul,←Real.exp_add,←Real.exp_add,show β*((z.re-r)+T)+ -β*T + -β*(z.re-r)=0 by ring,Real.exp_zero]
  calc C*(g q-f q)*Real.exp (-β*(z.re-r))=(g q-f q)*(C*Real.exp (-β*(z.re-r))):=by ring
       _≤_:=final
       _=(g z-f z)*(B*Real.exp (β*((z.re-r)+T))*(C*Real.exp (-β*(z.re-r)))):=by ring
       _=_:=by rw [price,mul_one]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_reference_separation_on_the_inner_cylinder_at_one_angle_controls_the_whole_ordered_true_separation_from_below_on_an_infinite_buffered_fundamental_turn_at_any_prescribed_radial_power
