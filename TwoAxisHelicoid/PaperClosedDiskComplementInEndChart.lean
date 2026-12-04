import TwoAxisHelicoid.PaperRegularCutComplementSides
import TwoAxisHelicoid.RegularPlanarPatchClosedDisk
import TwoAxisHelicoid.PlanarChartComplement
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
/-- A connected regular open core whose compact connected complement fits in a
single plane chart has exactly a closed disk on its other side. -/
theorem regular_core_has_closed_disk_complement_in_plane_chart
    {M:Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
    {C:Set M} (op:IsOpen C) (conn:IsPreconnected C) (outside:IsPreconnected Cᶜ) (nonempty:Cᶜ.Nonempty) (compact:IsCompact Cᶜ)
    {j:ℂ→M} (emb:IsOpenEmbedding j) (inside:Cᶜ⊆range j) (extra:∃y,y∉range j)
    (reg:∀x∈frontier C,∃e:OpenPartialHomeomorph M (ℝ×ℝ),x∈e.source ∧ e.IsImage C (Iio 0 ×ˢ univ)):
    ∃D:closedBall (0:ℂ) 1≃ₜ(Cᶜ:Set M),∀z,z.1∈ball (0:ℂ) 1↔(D z).1∉closure C:=by
  let V:=(closure C)ᶜ
  let W:=j ⁻¹' V
  obtain ⟨cl,_,connected,side⟩:=regular_cut_has_regular_opposite_side op outside reg
  have kv:IsCompact (closure V):=cl.symm ▸ compact
  have vc:IsConnected V:=⟨(closure_nonempty_iff.mp (show (closure V).Nonempty from cl.symm ▸ nonempty)),connected⟩
  have opV:IsOpen V:=isClosed_closure.isOpen_compl
  have vj:V⊆range j:=fun _ h=>inside (fun hc=>h (subset_closure hc))
  have kw':=emb.isEmbedding.isInducing.isCompact_preimage' compact inside
  have fit:W⊆j ⁻¹' Cᶜ:=preimage_mono (fun _ h=>fun hc=>h (subset_closure hc))
  have kw:IsCompact (closure W):=kw'.of_isClosed_subset isClosed_closure (closure_minimal fit kw'.isClosed)
  have outsideV:IsPreconnected Vᶜ:=by rw [show V=(closure C)ᶜ from rfl,compl_compl];exact conn.closure
  have eq:j '' W=id '' V:=by rw [image_id];exact image_preimage_eq_of_subset vj
  obtain ⟨D,hD⟩:=regular_planar_patch_closed_disk emb IsOpenEmbedding.id (opV.preimage emb.continuous)
    (vc.preimage_of_isOpenMap emb.injective emb.isOpenMap vj) kw (chart_spherical_complement_preconnected emb vj outsideV extra) opV kv eq side
  exact ⟨D.trans (Homeomorph.setCongr cl),hD⟩
/-- Transferring a compact regular curve cut through an actual open surface
embedding introduces no new boundary at the ambient end. -/
theorem regular_boundary_charts_through_open_embedding
    {M E:Type*} [TopologicalSpace M] [TopologicalSpace E] [T2Space E] {i:M→E} (emb:IsOpenEmbedding i)
    {C:Set M} (compact:IsCompact (closure C)) (reg:∀x∈frontier C,∃e:OpenPartialHomeomorph M (ℝ×ℝ),x∈e.source ∧ e.IsImage C (Iio 0 ×ˢ univ)):
    ∀y∈frontier (i '' C),∃e:OpenPartialHomeomorph E (ℝ×ℝ),y∈e.source ∧ e.IsImage (i '' C) (Iio 0 ×ˢ univ):=by
  intro y hy
  have sub:closure (i '' C)⊆i '' closure C:=closure_minimal (image_mono subset_closure) (compact.image emb.continuous).isClosed
  obtain ⟨x,_,rfl⟩:=sub hy.1
  have arc:x∈frontier C:=by
    have pre: x∈i ⁻¹' frontier (i '' C):=hy
    rwa [emb.isOpenMap.preimage_frontier_eq_frontier_preimage emb.continuous,preimage_image_eq _ emb.injective] at pre
  obtain ⟨e,xe,s⟩:=reg x arc
  let d:=e.lift_openEmbedding emb
  refine ⟨d,mem_image_of_mem i xe,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  rw [show d (i w)=e w from e.lift_openEmbedding_apply emb,emb.injective.mem_set_image]
  exact s hw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_core_has_closed_disk_complement_in_plane_chart
#print axioms TwoAxisHelicoid.Paper.regular_boundary_charts_through_open_embedding

