import TwoAxisHelicoid.PaperTheSignedLogarithmicFluxAcrossAnAnnulusCountsEverySimpleMaterialFiberWithItsOrientation
import TwoAxisHelicoid.PaperRegularRealHeightComponentsSeparateEveryExactComplexFiberOnTheActualAnnulus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric MeasureTheory
open scoped Topology

private theorem zero_set_discrete_in_analytic_region {U:Set ℂ}{f:ℂ→ℂ}
    (an:AnalyticOnNhd ℂ f U)(connected:IsPreconnected U)(non:¬EqOn f 0 U):
    IsDiscrete {z∈U|f z=0}:=by
  apply isDiscrete_iff_nhdsNE.mpr
  intro z hz
  rw [Filter.inf_principal_eq_bot]
  have loc:∀ᶠ y in 𝓝[≠] z,f y≠0:=by
    by_contra fail
    exact non (an.eqOn_zero_of_preconnected_of_frequently_eq_zero connected hz.1
      (by simpa only [Filter.Frequently,not_not] using fail))
  exact loc.mono fun _ hy hz'=>hy hz'.2

/-- The critical values of a nonconstant holomorphic height in an open
connected parameter region form a countable subset of the complex plane. -/
theorem original_analytic_height_has_only_countably_many_complex_critical_values
    {U:Set ℂ}(op:IsOpen U)(conn:IsPreconnected U){F:ℂ→ℂ}(an:AnalyticOnNhd ℂ F U)
    (non:∃z∈U,∃w∈U,F z≠F w):
    (F '' {z∈U|deriv F z=0}).Countable:=by
  apply Set.Countable.image
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply zero_set_discrete_in_analytic_region an.deriv conn
  intro eq
  obtain ⟨c,all⟩:=op.exists_is_const_of_deriv_eq_zero conn an.differentiableOn eq
  obtain ⟨z,hz,w,hw,ne⟩:=non
  exact ne ((all z hz).trans (all w hw).symm)

/-- On all sufficiently deep circles avoiding a countable set of radii,
the signed logarithmic winding of an infinitely attained regular value
tends to minus infinity in the orientation of increasing angle. -/
theorem cofinally_infinite_simple_fibers_force_negative_divergence_of_annular_logarithmic_turning
    {r t:ℝ}(rp:0<r)(rt:r<t){F:ℂ→ℂ}(an:AnalyticOnNhd ℂ F {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    (w:ℂ)(regular:∀z:ℂ,r<‖z‖→‖z‖<t→F z=w→deriv F z≠0)
    (many:∀b∈Ioo r t,{z:ℂ|r<‖z‖ ∧ ‖z‖<b ∧ F z=w}.Infinite):
    ∃E:Set ℝ,E.Countable ∧ (∀ρ∈Ioo r t,ρ∈E ↔ ∃z:ℂ,‖z‖=ρ ∧ F z=w) ∧
      ∀B:ℝ,∀ᶠ ρ:ℝ in 𝓝[>] r,ρ∉E→
        (circleIntegral (logDeriv (fun z=>F z-w)) 0 ρ/(2*Real.pi*I)).re<B:=by
  classical
  let U: Set ℂ:={z|r<‖z‖ ∧ ‖z‖<t}
  let f(z:ℂ):=F z-w
  have af:AnalyticOnNhd ℂ f U:=fun z hz=>(an z hz).sub analyticAt_const
  have df(z:ℂ)(hz:z∈U):deriv f z=deriv F z:=((an z hz).differentiableAt.hasDerivAt.sub_const w).deriv
  let S:Set ℂ:={z∈U|f z=0}
  have op:IsOpen U:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have dis:IsDiscrete S:=by
    apply zero_set_discrete_in_analytic_region af (complex_open_annulus_isPreconnected rp.le)
    intro all
    obtain ⟨b,rb,bt⟩:=exists_between rt
    obtain ⟨z,lo,hi,hit⟩:=(many b ⟨rb,bt⟩).nonempty
    have zu:z∈U:=⟨lo,hi.trans bt⟩
    have eq:f=ᶠ[𝓝 z] 0:=all.eventuallyEq_of_mem (op.mem_nhds zu)
    apply regular z lo (hi.trans bt) hit
    rw [←df z zu,eq.deriv_eq];simp
  let E: Set ℝ:=(fun z:ℂ=>‖z‖) '' S
  have ec:E.Countable:=((HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete dis).image _
  have mark(ρ:ℝ)(ht:ρ∈Ioo r t):ρ∈E ↔ ∃z:ℂ,‖z‖=ρ ∧ F z=w:=by
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,rfl,sub_eq_zero.mp hz.2⟩
    · rintro ⟨z,rad,hit⟩
      exact ⟨z,⟨⟨ht.1.trans_eq rad.symm,rad.trans_lt ht.2⟩,sub_eq_zero.mpr hit⟩,rad⟩
  refine ⟨E,ec,mark,?_⟩
  obtain ⟨b,off,bt⟩:=(ec.dense_compl ℝ).exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr rt)
  let c:ℂ:=2*Real.pi*I
  have cn:c≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  let W(ρ:ℝ):=(circleIntegral (logDeriv f) 0 ρ/c).re
  intro B
  obtain ⟨n,nn⟩:=exists_nat_gt (W b-B)
  obtain ⟨T,sub,card⟩:=(many b bt).exists_subset_card_eq n
  have shrink:∀ᶠ ρ:ℝ in 𝓝[>] r,∀z∈T,ρ<‖z‖:=by
    apply (Filter.eventually_all_finset T).mpr
    exact fun z hz=>nhdsWithin_le_nhds (gt_mem_nhds (sub hz).1)
  filter_upwards [shrink,self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds bt.1)] with ρ under rρ ρb
  intro clean
  have pos:r<ρ:=rρ
  let K:Set ℂ:={z|ρ≤‖z‖ ∧ ‖z‖≤b}
  have cl:IsClosed K:=(isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have ck:IsCompact K:=(isCompact_closedBall (0:ℂ) b).of_isClosed_subset cl (fun _ hz=>mem_closedBall_zero_iff.mpr hz.2)
  have ku:K⊆U:=fun _ hz=>⟨pos.trans_le hz.1,hz.2.trans_lt bt.2⟩
  let J: Set ℂ:=K∩f ⁻¹' {0}
  have cj:IsClosed J:=(af.continuousOn.mono ku).preimage_isClosed_of_isClosed cl isClosed_singleton
  have fin:J.Finite:=(ck.of_isClosed_subset cj inter_subset_left).finite (dis.mono (fun z (hz:z∈J)=>⟨ku hz.1,hz.2⟩))
  let Z:=fin.toFinset
  have iff(z:ℂ)(lo:ρ≤‖z‖)(hi:‖z‖≤b):f z=0 ↔ z∈Z:=by
    change f z=0 ↔ z∈fin.toFinset
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h=>⟨⟨lo,hi⟩,h⟩,fun h=>h.2⟩
  have all(z:ℂ)(hz:z∈Z):ρ<‖z‖ ∧ ‖z‖<b ∧ deriv f z≠0:=by
    have zj:z∈J:=fin.mem_toFinset.mp hz
    have zu:=ku zj.1
    have hit:F z=w:=sub_eq_zero.mp zj.2
    refine ⟨zj.1.1.lt_of_ne (fun eq=>clean ((mark ρ ⟨pos,ρb.trans bt.2⟩).mpr ⟨z,eq.symm,hit⟩)),
      zj.1.2.lt_of_ne (fun eq=>off ((mark b bt).mpr ⟨z,eq,hit⟩)),?_⟩
    rw [df z zu];exact regular z zu.1 zu.2 hit
  have diff:=signed_logarithmic_circle_integral_difference_counts_simple_annular_fibers op (rp.trans pos) ρb
    (fun z lo hi=>ku ⟨lo,hi⟩) Z f af iff all
  have subset:T⊆Z:=by
    intro z hz
    exact (iff z (under z hz).le (sub hz).2.1.le).mp (sub_eq_zero.mpr (sub hz).2.2)
  have cnt: (n:ℝ)≤(Z.card:ℝ):=by exact_mod_cast card ▸ Finset.card_le_card subset
  have divide:=congrArg (fun v:ℂ=>(v/c).re) diff
  change ((circleIntegral (logDeriv f) 0 b-circleIntegral (logDeriv f) 0 ρ)/c).re=((Z.card:ℂ)*c/c).re at divide
  rw [sub_div,sub_re,mul_div_cancel_right₀ _ cn] at divide
  change W ρ<B
  change W b-W ρ=(Z.card:ℝ) at divide
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_analytic_height_has_only_countably_many_complex_critical_values
#print axioms TwoAxisHelicoid.Paper.cofinally_infinite_simple_fibers_force_negative_divergence_of_annular_logarithmic_turning

