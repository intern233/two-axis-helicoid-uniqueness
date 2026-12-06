import TwoAxisHelicoid.PaperEveryProperRealHeightOnALocallyConnectedTrueLatitudeWithInfinitelyManyComponentsHasGenuineTurningPointsAtArbitrarilyLargeAbsoluteHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Compactness of exact level slabs in an open punctured disk. No
extension of either function across the missing point is required. -/
theorem on_a_continuous_real_level_separated_from_the_outer_rim_of_a_punctured_disk_any_height_escaping_in_absolute_value_along_that_level_is_proper
    {r:ℝ}(u h:ℂ→ℝ)(c:ℝ):
    let Ω:={z:ℂ|0<‖z‖ ∧ ‖z‖<r}
    ContinuousOn u Ω → ContinuousOn h Ω →
    (∃R<r,∀z∈Ω,u z=c → ‖z‖≤R) →
    (∀A:ℝ,∃δ>0,∀z∈Ω,‖z‖<δ → u z=c → A < |h z|) →
    let L:=(fun z:Ω=>u z.val) ⁻¹' {c}
    IsProperMap (fun z:L=>h z.val.val):=by
  intro Ω cu ch outer escape L
  have uh:Continuous (fun z:Ω=>u z.val):=continuousOn_iff_continuous_domRestrict.mp cu
  have hh:Continuous (fun z:Ω=>h z.val):=continuousOn_iff_continuous_domRestrict.mp ch
  have lc:IsClosed L:=isClosed_singleton.preimage uh
  have hc:Continuous (fun z:L=>h z.val.val):=hh.comp continuous_subtype_val
  obtain ⟨R,rr,stop⟩:=outer
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,?_⟩
  intro K ck
  obtain ⟨A,bound⟩:=ck.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  obtain ⟨δ,dp,far⟩:=escape A
  let V:=closedBall (0:ℂ) R \ ball 0 δ
  have cp:IsCompact V:=(isCompact_closedBall _ _).diff isOpen_ball
  have inside:V⊆Ω:=by
    intro z zh
    have lo:δ≤‖z‖:=not_lt.mp (fun small=>zh.2 (mem_ball_zero_iff.mpr small))
    exact ⟨dp.trans_le lo,(mem_closedBall_zero_iff.mp zh.1).trans_lt rr⟩
  have av:IsCompact ((Subtype.val:Ω→ℂ) ⁻¹' V):=(Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe];exact inside)).mpr cp
  apply (lc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage av).of_isClosed_subset (ck.isClosed.preimage hc)
  intro z hz
  have uv:u z.val.val=c:=z.property
  have ht:|h z.val.val|≤A:=bound _ hz
  exact ⟨mem_closedBall_zero_iff.mpr (stop _ z.val.property uv),fun small=>(far _ z.val.property (mem_ball_zero_iff.mp small) uv).not_ge ht⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_continuous_real_level_separated_from_the_outer_rim_of_a_punctured_disk_any_height_escaping_in_absolute_value_along_that_level_is_proper
