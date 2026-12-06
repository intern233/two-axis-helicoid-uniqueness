import TwoAxisHelicoid.PaperAllButCountablyManyRealGaussLogarithmLevelsOnAnOpenPuncturedDiskHaveOpenConnectedComponentsAndNonvanishingComplexDerivativeThroughout
import TwoAxisHelicoid.PaperOnARealLogGaussLevelAGenuineLocalExtremumOfAnotherHolomorphicPhysicalHeightForcesTheirComplexDifferentialsToHaveRealRatio
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology
theorem an_essential_holomorphic_logarithm_on_a_punctured_disk_whose_real_height_escapes_on_each_strict_level_has_genuine_regular_turns_at_arbitrarily_large_heights_on_every_generic_high_level
    {t:ℝ}(tp:0<t)(J H:ℂ→ℂ)(ess:¬MeromorphicAt J 0)
    (aj:AnalyticOnNhd ℂ J {z:ℂ|0<‖z‖ ∧ ‖z‖<t})(ah:AnalyticOnNhd ℂ H {z:ℂ|0<‖z‖ ∧ ‖z‖<t})
    (escape:∀c>0,∀A:ℝ,∀ᶠ z in 𝓝[≠](0:ℂ),(J z).re=c → A < |(H z).re|):
    ∃C>0,∃B:Set ℝ,B.Countable ∧ ∀c>C,c∉B → ∀T:ℝ,∃z:ℂ,
      0<‖z‖ ∧ ‖z‖<t ∧ (J z).re=c ∧ T < |(H z).re| ∧ deriv J z≠0 ∧
      (deriv H z/deriv J z).im=0:=by
  classical
  let r:=t/2
  have rp:0<r:=half_pos tp
  have rt:r<t:=half_lt_self tp
  let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<r}
  let u:=fun z:Ω=>(J z).re
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have inside:Ω⊆{z:ℂ|0<‖z‖ ∧ ‖z‖<t}:=fun _ hz=>⟨hz.1,hz.2.trans rt⟩
  have an:AnalyticOnNhd ℂ J Ω:=aj.mono inside
  have all(c:ℝ):∃z:Ω,u z=c:=by
    obtain ⟨z,_,zp,zt,y,_,eq⟩:=an_isolated_nonmeromorphic_holomorphic_function_hits_every_prescribed_segment_in_every_deleted_neighborhood J rp an ess univ univ_mem (c:ℂ) I I_ne_zero
    exact ⟨⟨z,zp,zt⟩,by change (J z).re=c;rw [eq];simp⟩
  obtain ⟨a,aa⟩:=all 0
  obtain ⟨b,bb⟩:=all 1
  have non:∃p q:Ω,u p≠u q:=⟨a,b,by rw [aa,bb];norm_num⟩
  obtain ⟨B,bc,det⟩:=one_finitely_partitioned_regular_level_of_a_punctured_holomorphic_height_detects_its_meromorphic_extension rp J an non
  obtain ⟨E,ec,reg⟩:=all_but_countably_many_real_levels_of_a_nonconstant_holomorphic_function_on_a_punctured_disk_have_open_connected_components_and_genuine_nonzero_complex_derivative rp J an non
  let K:=closedBall (0:ℂ) r \ ball 0 (r/2)
  have ck:IsCompact K:=(isCompact_closedBall _ _).diff isOpen_ball
  have ki:K⊆{z:ℂ|0<‖z‖ ∧ ‖z‖<t}:=by
    intro z hz
    exact ⟨(half_pos rp).trans_le (not_lt.mp fun lo=>hz.2 (mem_ball_zero_iff.mpr lo)),(mem_closedBall_zero_iff.mp hz.1).trans_lt rt⟩
  have cq:ContinuousOn (fun z=>(J z).re) K:=continuous_re.comp_continuousOn (aj.continuousOn.mono ki)
  obtain ⟨A,bd⟩:=ck.exists_bound_of_continuousOn cq
  refine ⟨max A 1,zero_lt_one.trans_le (le_max_right ..),B∪E,bc.union ec,?_⟩
  intro c big cb T
  have cp:0<c:=(zero_lt_one.trans_le (le_max_right ..)).trans big
  have rg:=reg c (fun h=>cb (Or.inr h))
  have many:(range (connectedComponent:(u ⁻¹' {c})→Set (u ⁻¹' {c}))).Infinite:=fun fin=>ess ((det c (fun h=>cb (Or.inl h))).1 fin)
  have far(L:ℝ):∃δ>0,∀z∈Ω,‖z‖<δ → (J z).re=c → L < |(H z).re|:=by
    obtain ⟨δ,dp,sub⟩:=Metric.mem_nhdsWithin_iff.mp (escape c cp L)
    exact ⟨δ,dp,fun z hz small=>sub (show z ∈ ball (0:ℂ) δ ∩ {0}ᶜ from ⟨mem_ball_zero_iff.mpr small,norm_pos_iff.mp hz.1⟩)⟩
  have rim:∃R<r,∀z∈Ω,(J z).re=c → ‖z‖≤R:=by
    refine ⟨r/2,half_lt_self rp,?_⟩
    intro z hz val
    by_contra! large
    have zk:z∈K:=⟨mem_closedBall_zero_iff.mpr hz.2.le,fun lo=>large.not_ge (mem_ball_zero_iff.mp lo).le⟩
    have v:=bd z zk
    exact ((le_max_left ..).trans_lt big).not_ge (by simpa only [Real.norm_eq_abs,val,abs_of_pos cp] using v)
  have proper:=on_a_continuous_real_level_separated_from_the_outer_rim_of_a_punctured_disk_any_height_escaping_in_absolute_value_along_that_level_is_proper (fun z=>(J z).re) (fun z=>(H z).re) c (continuous_re.comp_continuousOn an.continuousOn) (continuous_re.comp_continuousOn (ah.mono inside).continuousOn) rim far
  obtain ⟨z,zt,tr⟩:=an_infinite_family_of_open_connected_components_of_a_proper_real_height_level_forces_genuine_local_height_extrema_at_arbitrarily_large_absolute_height (fun z:u ⁻¹' {c}=>(H z.val.val).re) proper (fun p=>(rg p).1) many T
  have turn:=a_local_extremum_of_one_holomorphic_real_height_on_a_regular_real_level_of_another_forces_their_complex_derivative_ratio_to_be_real op J H c z (an _ z.val.property) (ah _ (inside z.val.property)) (tr.imp And.right And.right)
  exact ⟨z.val.val,(inside z.val.property).1,(inside z.val.property).2,z.property,zt,(rg z).2,turn⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_essential_holomorphic_logarithm_on_a_punctured_disk_whose_real_height_escapes_on_each_strict_level_has_genuine_regular_turns_at_arbitrarily_large_heights_on_every_generic_high_level
