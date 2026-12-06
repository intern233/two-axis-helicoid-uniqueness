import TwoAxisHelicoid.PaperAllButFinitelyManyWholePhysicalSectionComponentsAvoidEachPrescribedCompactCore
import TwoAxisHelicoid.OnePointComplexInversion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
theorem infinitely_many_open_real_line_components_of_a_punctured_disk_level_separated_from_its_outer_collar_supply_actual_closed_embedded_level_lines_beyond_every_radius_of_the_inverted_plane
    {r a:ℝ}(ar:a<r)(F:ℂ→ℝ)(c:ℝ)
    (cont:ContinuousOn F {z:ℂ|0<‖z‖ ∧ ‖z‖<r}):
    let Ω:Set ℂ:={z|0<‖z‖ ∧ ‖z‖<r}
    let u:=fun z:Ω=>F z
    let L:=u ⁻¹' {c}
    (∀p:L,‖p.val.val‖≤a)→
    (∀p:L,IsOpen (connectedComponent p) ∧ Nonempty (ℝ≃ₜconnectedComponent p))→
    (range (connectedComponent:L→Set L)).Infinite→
    ∀B:ℝ,∃γ:ℝ→ℂ,IsClosedEmbedding γ ∧ ∀t,F ((γ t)⁻¹)=c ∧ B<‖γ t‖:=by
  intro Ω u L bound components many B
  have cu:Continuous u:=continuousOn_iff_continuous_domRestrict.mp cont
  have cl:IsClosed L:=isClosed_singleton.preimage cu
  let Z:=fun p:L=>(p.val.val:ℂ)
  have Zc:Continuous Z:=continuous_subtype_val.comp continuous_subtype_val
  have cn(p:L):Z p≠0:=norm_pos_iff.mp p.val.property.1
  have comp(δ:ℝ)(dp:0<δ):IsCompact {p:L|δ≤‖Z p‖}:=by
    let K:=closedBall (0:ℂ) a \ ball 0 δ
    have ck:IsCompact K:=(isCompact_closedBall _ _).diff isOpen_ball
    have sub:K⊆range (Subtype.val:Ω→ℂ):=by
      rw [Subtype.range_coe]
      intro z hz
      exact ⟨dp.trans_le (not_lt.mp fun lt=>hz.2 (mem_ball_zero_iff.mpr lt)),(mem_closedBall_zero_iff.mp hz.1).trans_lt ar⟩
    have inΩ:=Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' ck sub
    have inL:=cl.isClosedEmbedding_subtypeVal.isCompact_preimage inΩ
    convert inL using 1
    ext p
    change δ≤‖Z p‖ ↔ Z p∈closedBall 0 a ∧ Z p∉ball 0 δ
    simp only [mem_closedBall_zero_iff,mem_ball_zero_iff,not_lt]
    exact ⟨fun yes=>⟨bound p,yes⟩,And.right⟩
  let b:=max B 1
  have bp:0<b:=zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨_,⟨p,rfl⟩,separate⟩:=(infinitely_many_whole_open_components_avoid_each_prescribed_compact_set (fun p=>(components p).1) many _ (comp b⁻¹ (inv_pos.mpr bp))).nonempty
  obtain ⟨e⟩:=(components p).2
  let k:=fun t:ℝ=>(e t).val
  have ke:IsClosedEmbedding k:=isClosed_connectedComponent.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
  let z:=Z ∘ k
  have nc(t:ℝ):z t≠0:=cn (k t)
  have cz:Continuous z:=Zc.comp ke.continuous
  have lim:Tendsto z (cocompact ℝ) (𝓝[≠] (0:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply Metric.tendsto_nhds.mpr
      intro δ dp
      filter_upwards [(ke.isCompact_preimage (comp δ dp)).compl_mem_cocompact] with t ht
      rw [dist_zero_right]
      exact lt_of_not_ge ht
    · exact Eventually.of_forall nc
  let γ:=fun t:ℝ=>(z t)⁻¹
  have cg:Continuous γ:=cz.inv₀ nc
  have onto:Tendsto γ (cocompact ℝ) (cocompact ℂ):=by
    rw [←Metric.cobounded_eq_cocompact (α:=ℂ)]
    exact tendsto_inv₀_nhdsNE_zero.comp lim
  have em:IsClosedEmbedding γ:=Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap cg
    (inv_injective.comp (Subtype.val_injective.comp (Subtype.val_injective.comp ke.injective))) (isProperMap_iff_tendsto_cocompact.mpr ⟨cg,onto⟩).isClosedMap
  refine ⟨γ,em,fun t=>⟨?_,?_⟩⟩
  · change F ((z t)⁻¹)⁻¹=c
    rw [inv_inv];exact (k t).property
  · have lo:‖z t‖<b⁻¹:=lt_of_not_ge fun large=>Set.disjoint_left.mp separate (e t).property large
    change B<‖(z t)⁻¹‖
    rw [norm_inv]
    exact (le_max_left B 1).trans_lt ((lt_inv_comm₀ bp (norm_pos_iff.mpr (nc t))).mpr lo)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.infinitely_many_open_real_line_components_of_a_punctured_disk_level_separated_from_its_outer_collar_supply_actual_closed_embedded_level_lines_beyond_every_radius_of_the_inverted_plane
