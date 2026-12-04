import TwoAxisHelicoid.PaperBlowdownUniformDiskTopology
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
/-- On a path connected, locally connected space every compact core
eventually lies in one fixed-base component of the physical ball exhaustion. -/
theorem compact_set_eventually_in_distinguished_ball_component
    {M E:Type*} [TopologicalSpace M] [PathConnectedSpace M] [LocallyConnectedSpace M]
    [NormedAddCommGroup E] (X:M→E) (cont:Continuous X) (p:M) {K:Set M} (compact:IsCompact K):
    ∃B:ℝ,0<B ∧ ∀r:ℝ,B≤r→K⊆connectedComponentIn (X ⁻¹' ball 0 r) p:=by
  let V:=fun r:ℝ=>connectedComponentIn (X ⁻¹' ball 0 r) p
  have mono:Monotone V:=fun _ _ le=>connectedComponentIn_mono p (preimage_mono (ball_subset_ball le))
  have covered:K⊆⋃r,V r:=by
    intro q _
    let path:=PathConnectedSpace.somePath p q
    obtain ⟨b,bound⟩:=((isCompact_range path.continuous).image cont).isBounded.exists_norm_le
    let r:=b+1
    have sub:range path⊆X ⁻¹' ball 0 r:=by
      intro y hy
      have h:=bound (X y) (mem_image_of_mem X hy)
      change dist (X y) 0<r
      rw [dist_zero_right]
      linarith only [h]
    have inner:range path⊆V r:=(isConnected_range path.continuous).isPreconnected.subset_connectedComponentIn ⟨0,path.source⟩ sub
    exact mem_iUnion.mpr ⟨r,inner ⟨1,path.target⟩⟩
  obtain ⟨b,contains⟩:=compact.elim_directed_cover V (fun _=>(isOpen_ball.preimage cont).connectedComponentIn) covered
    (fun r t=>⟨max r t,mono (le_max_left _ _),mono (le_max_right _ _)⟩)
  exact ⟨max b 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun r hr=>contains.trans (mono ((le_max_left _ _).trans hr))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_set_eventually_in_distinguished_ball_component

