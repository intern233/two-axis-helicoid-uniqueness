import TwoAxisHelicoid.PaperTwoCommonContactTracesInheritAllStrictlySubcriticalSlices
import TwoAxisHelicoid.PaperBothFirstMergerTracesSpanEveryCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology

/-- Each of the two fixed, macroscopic arm traces separately spans every
central planar slice all the way to the exact first sphere. -/
theorem TwoArmFirstMergerContact.each_fixed_trace_spans_every_central_slice_up_to_radius_one
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}{D:FirstMergerRawBlowdown s core a}(C:TwoArmFirstMergerContact D)
    (F:HelicoidSpatialFrame){T:Set E3}(which:T=C.trace (fun _=>core) ∨ T=C.trace D.marks.point):
    let K:=connectedComponentIn (T∩(blowdownFrameLinearHeight F) ⁻¹' {0}) 0
    IsCompact K ∧ IsConnected K ∧ 0∈K ∧ ∃z∈K,‖z‖=1:=by
  intro K
  obtain ⟨tc,_,sub,oz,_⟩:=C.both_compact_connected_traces_span_origin_and_common_sphere_contact _ which
  let S:=T∩(blowdownFrameLinearHeight F) ⁻¹' {0}
  have sc:IsCompact S:=tc.inter_right (isClosed_singleton.preimage (blowdownFrameLinearHeight F).continuous)
  have os:(0:E3)∈S:=⟨oz,by simp⟩
  let p:S:=⟨0,os⟩
  let _ : CompactSpace S:=isCompact_iff_compactSpace.mp sc
  have compact:IsCompact K:=by
    change IsCompact (connectedComponentIn S 0)
    rw [connectedComponentIn_eq_image os]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have zero:(0:E3)∈K:=mem_connectedComponentIn os
  obtain ⟨z,zk,hi⟩:=compact.exists_isMaxOn ⟨0,zero⟩ continuous_norm.continuousOn
  have zle:‖z‖≤1:=mem_closedBall_zero_iff.mp (sub (connectedComponentIn_subset S 0 zk).1).1
  refine ⟨compact,⟨⟨0,zero⟩,isPreconnected_connectedComponentIn⟩,zero,z,zk,le_antisymm zle ?_⟩
  by_contra! below
  let b:=(‖z‖+1)/2
  have bp:0<b:=by dsimp [b];positivity
  have small:b<1:=by dsimp [b];linarith
  have interim:∃V:Set E3,IsConnected V ∧ 0∈V ∧ V⊆S ∧ ∃w∈V,‖w‖=b:=by
    rcases which with left|right
    · obtain ⟨V,_,cn,vo,vsub,reach⟩:=D.both_traces_have_connected_slices_from_origin_to_every_circle F bp small.le
        (D.coreTrace b) (by simp)
      exact ⟨V,cn,vo,fun w hw=>⟨left ▸ (C.contains_its_original_strictly_subcritical_traces small).1 (vsub hw).2,(vsub hw).1.2⟩,reach⟩
    · obtain ⟨V,_,cn,vo,vsub,reach⟩:=D.the_same_seed_trace_has_arms_in_every_central_plane F bp small.le
      exact ⟨V,cn,vo,fun w hw=>⟨right ▸ (C.contains_its_original_strictly_subcritical_traces small).2 (vsub hw).2,(vsub hw).1.2⟩,reach⟩
  obtain ⟨V,cn,vo,vs,w,wv,e⟩:=interim
  have wk:w∈K:=cn.isPreconnected.subset_connectedComponentIn vo vs wv
  have big:=hi wk
  change ‖w‖≤‖z‖ at big
  rw [e] at big;dsimp [b] at big;linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.TwoArmFirstMergerContact.each_fixed_trace_spans_every_central_slice_up_to_radius_one
