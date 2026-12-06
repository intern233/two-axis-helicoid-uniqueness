import TwoAxisHelicoid.PaperTheFixedPhysicalHeightOnTheWholeClosedMiddleGaussLatitudeBandOfEveryUnmarkedOriginalSurfaceIsAProperMapAndControlsItsEuclideanRadiusLinearlyOutsideOneCompactCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Infinitely many open components cannot all meet a compact height slab.
On each component missing the slab, the proper absolute height must turn. -/
theorem an_infinite_family_of_open_connected_components_of_a_proper_real_height_level_forces_genuine_local_height_extrema_at_arbitrarily_large_absolute_height
    {M:Type*}[TopologicalSpace M][T2Space M](h:M→ℝ)(proper:IsProperMap h)
    (openC:∀p:M,IsOpen (connectedComponent p))(many:(range (connectedComponent:M→Set M)).Infinite)
    (T:ℝ):∃p:M,T < |h p| ∧ ((0<h p ∧ IsLocalMin h p) ∨ (h p<0 ∧ IsLocalMax h p)):=by
  classical
  let b:=max T 1
  let K:=h ⁻¹' Icc (-b) b
  have ck:IsCompact K:=proper.isCompact_preimage isCompact_Icc
  obtain ⟨F,cover⟩:=ck.elim_finite_subcover connectedComponent openC (fun z _=>mem_iUnion.mpr ⟨z,mem_connectedComponent⟩)
  have finite:(connectedComponent '' (F:Set M)).Finite:=F.finite_toSet.image _
  have out:¬range (connectedComponent:M→Set M)⊆connectedComponent '' (F:Set M):=fun sub=>many (finite.subset sub)
  obtain ⟨C,⟨v,rfl⟩,miss⟩:=not_subset.mp out
  let C:=connectedComponent v
  have huge(p:M)(pin:p∈C):b < |h p|:=by
    by_contra! small
    have pk:p∈K:=abs_le.mp small
    obtain ⟨q,hq⟩:=mem_iUnion.mp (cover pk)
    obtain ⟨qF,pq⟩:=mem_iUnion.mp hq
    exact miss ⟨q,qF,(connectedComponent_eq pq).trans (connectedComponent_eq pin).symm⟩
  let D:=C ∩ h ⁻¹' Icc (-|h v|) |h v|
  have compact:IsCompact D:= (proper.isCompact_preimage isCompact_Icc).of_isClosed_subset (isClosed_connectedComponent.inter (isClosed_Icc.preimage proper.continuous)) inter_subset_right
  have vin:v∈D:=⟨mem_connectedComponent,abs_le.mp le_rfl⟩
  obtain ⟨p,pD,least⟩:=compact.exists_isMinOn ⟨v,vin⟩ proper.continuous.abs.continuousOn
  have pC:p∈C:=pD.1
  have pc:|h p|≤|h v|:=least vin
  have localMin:IsLocalMin (fun z=>|h z|) p:=by
    filter_upwards [(openC v).mem_nhds pC] with z zc
    by_cases cap:|h z|≤|h v|
    · exact least ⟨zc,abs_le.mp cap⟩
    · exact pc.trans (le_of_not_ge cap)
  have big:=huge p pC
  refine ⟨p,(le_max_left T 1).trans_lt big,?_⟩
  have nonzero:h p≠0:=abs_pos.mp ((show 0<b from zero_lt_one.trans_le (le_max_right ..)).trans big)
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · refine Or.inr ⟨neg,?_⟩
    filter_upwards [localMin,proper.continuous.continuousAt.eventually_lt_const neg] with z min sz
    simpa only [abs_of_neg neg,abs_of_neg sz,neg_le_neg_iff] using min
  · refine Or.inl ⟨pos,?_⟩
    filter_upwards [localMin,proper.continuous.continuousAt.eventually_const_lt pos] with z min sz
    simpa only [abs_of_pos pos,abs_of_pos sz] using min
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_infinite_family_of_open_connected_components_of_a_proper_real_height_level_forces_genuine_local_height_extrema_at_arbitrarily_large_absolute_height
