import TwoAxisHelicoid.PaperAnInfiniteFamilyOfProperLineComponentsOnAPuncturedDiskLevelAwayFromItsOuterRimProvidesWholeProperLevelLinesBeyondEveryRadiusAfterComplexInversion
import TwoAxisHelicoid.PaperAllButCountablyManyRealGaussLogarithmLevelsOnAnOpenPuncturedDiskHaveOpenConnectedComponentsAndNonvanishingComplexDerivativeThroughout
import TwoAxisHelicoid.PaperAllRegularSignedHeightLines
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology
open scoped Topology

theorem outside_countably_many_real_levels_every_component_of_a_holomorphic_real_height_on_a_punctured_disk_is_homeomorphic_to_the_whole_real_line
    {t:ℝ}(tp:0<t)(F:ℂ→ℂ)(an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<t}):
    let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<t}
    let h:=fun z:Ω=>(F z).re
    ∃B:Set ℝ,B.Countable ∧ ∀c∉B,∀p:h ⁻¹' {c},Nonempty (ℝ≃ₜconnectedComponent p):=by
  intro Ω h
  let v:=fun z:Ω=>(F z).im
  have op:IsOpen Ω:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let _ : PreconnectedSpace Ω:=isPreconnected_iff_preconnectedSpace.mp (complex_open_annulus_isPreconnected (le_refl (0:ℝ)))
  let _ : Nonempty Ω:=by
    let a:ℝ:=t/2
    have pos:0<a:=by dsimp [a];linarith
    refine ⟨⟨(a:ℂ),?_⟩⟩
    simp only [Ω,mem_ofPred_eq,norm_real,Real.norm_eq_abs,abs_of_pos pos]
    dsimp [a];constructor <;> linarith
  let e:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:Ω→ℂ)
  have coords:HasSignedHolomorphicHeightCharts h v:=by
    intro p
    refine ⟨e,1,mem_univ p,Or.inl rfl,?_⟩
    have eql:(intrinsicComplexHeightPair h v 1) ∘ e.symm=ᶠ[𝓝 (p:ℂ)]F:=by
      filter_upwards [op.mem_nhds p.property] with w hw
      have back:(e.symm w:ℂ)=w:=op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv (Subtype.val:Ω→ℂ) ⟨⟨w,hw⟩,rfl⟩
      change (((F (e.symm w)).re:ℝ):ℂ)+I*(((1:ℝ)*(F (e.symm w)).im:ℝ):ℂ)=F w
      rw [back,one_mul,mul_comm I,re_add_im]
    exact (an p p.property).congr eql.symm
  let _ : ConnectedSpace Ω:= { toNonempty:=inferInstance, toPreconnectedSpace:=inferInstance }
  obtain ⟨B,bc,all⟩:=coords.countable_exceptions_all_lines
  exact ⟨B,bc,fun c out p=>(all c out p).2.2⟩

theorem for_every_essential_holomorphic_puncture_each_generic_sufficiently_high_real_level_has_whole_proper_lines_beyond_every_prescribed_inverted_radius
    {t:ℝ}(tp:0<t)(J:ℂ→ℂ)(ess:¬MeromorphicAt J 0)
    (aj:AnalyticOnNhd ℂ J {z:ℂ|0<‖z‖ ∧ ‖z‖<t}):
    ∃A>0,∃B:Set ℝ,B.Countable ∧ ∀c>A,c∉B→∀D:ℝ,∃γ:ℝ→ℂ,IsClosedEmbedding γ ∧
      ∀w,(J ((γ w)⁻¹)).re=c ∧ D<‖γ w‖:=by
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
  obtain ⟨T,tc,lines⟩:=outside_countably_many_real_levels_every_component_of_a_holomorphic_real_height_on_a_punctured_disk_is_homeomorphic_to_the_whole_real_line rp J an
  refine ⟨max A 1,zero_lt_one.trans_le (le_max_right ..),(B∪E)∪T,(bc.union ec).union tc,?_⟩
  intro c big outside
  have cp:0<c:=(zero_lt_one.trans_le (le_max_right ..)).trans big
  have rim(p:u ⁻¹' {c}):‖p.val.val‖≤r/2:=by
    by_contra! large
    have zk:p.val.val∈K:=⟨mem_closedBall_zero_iff.mpr p.val.property.2.le,fun lo=>large.not_ge (mem_ball_zero_iff.mp lo).le⟩
    have zc:(J p.val.val).re=c:=p.property
    exact ((le_max_left ..).trans_lt big).not_ge (by simpa only [Real.norm_eq_abs,zc,abs_of_pos cp] using bd _ zk)
  have generic:=reg c (fun yes=>outside (Or.inl (Or.inr yes)))
  have many:(range (connectedComponent:(u ⁻¹' {c})→Set (u ⁻¹' {c}))).Infinite:=fun fin=>ess ((det c (fun yes=>outside (Or.inl (Or.inl yes)))).1 fin)
  exact infinitely_many_open_real_line_components_of_a_punctured_disk_level_separated_from_its_outer_collar_supply_actual_closed_embedded_level_lines_beyond_every_radius_of_the_inverted_plane (half_lt_self rp) (fun z=>(J z).re) c (continuous_re.comp_continuousOn an.continuousOn) rim (fun p=>⟨(generic p).1,lines c (fun yes=>outside (Or.inr yes)) p⟩) many
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.outside_countably_many_real_levels_every_component_of_a_holomorphic_real_height_on_a_punctured_disk_is_homeomorphic_to_the_whole_real_line
#print axioms TwoAxisHelicoid.Paper.for_every_essential_holomorphic_puncture_each_generic_sufficiently_high_real_level_has_whole_proper_lines_beyond_every_prescribed_inverted_radius
