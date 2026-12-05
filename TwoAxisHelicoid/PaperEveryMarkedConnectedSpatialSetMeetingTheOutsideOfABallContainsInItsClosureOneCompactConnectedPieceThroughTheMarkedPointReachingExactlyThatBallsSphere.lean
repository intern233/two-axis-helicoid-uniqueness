import TwoAxisHelicoid.PaperCompactSliceComponentFrontier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
/-- Boundary bumping for the spatial closure of a connected trace.
Its marked component in the closed window itself reaches the sphere. -/
theorem a_connected_set_meeting_the_exterior_of_a_ball_has_a_compact_connected_piece_of_its_own_closure_joining_its_mark_to_the_actual_sphere
    {E:Type*}[MetricSpace E][ProperSpace E]{C:Set E}(connected:IsPreconnected C)
    (c x:E)(inside:x∈C){r:ℝ}(xr:dist x c≤r)(esc:∃y∈C,r<dist y c):
    ∃K:Set E,IsCompact K ∧ IsConnected K ∧ x∈K ∧ K⊆closure C∩closedBall c r ∧ ∃y∈K,dist y c=r:=by
  let A:=closure C∩closedBall c r
  have ac:IsCompact A:=(isCompact_closedBall c r).inter_left isClosed_closure
  let _:CompactSpace A:=isCompact_iff_compactSpace.mp ac
  have xc:x∈closure C:=subset_closure inside
  let p:A:=⟨x,xc,xr⟩
  have cross(W:Set E)(wc:IsCompact W)(sub:W⊆closedBall c r)(near:W∈𝓝 x):∃y∈frontier W,y∈closure C:=by
    by_contra! miss
    have cover:C⊆interior W ∪ Wᶜ:=by
      intro y hy
      by_cases mem:y∈W
      · left
        by_contra out
        exact miss y ⟨subset_closure mem,out⟩ (subset_closure hy)
      · exact Or.inr mem
    have left:=connected.subset_left_of_subset_union isOpen_interior wc.isClosed.isOpen_compl
      (Set.disjoint_left.mpr fun y hy hy'=>hy' (interior_subset hy)) cover (show (C∩interior W).Nonempty from ⟨x,inside,mem_interior_iff_mem_nhds.mpr near⟩)
    obtain ⟨y,cy,yr⟩:=esc
    exact yr.not_ge (sub (interior_subset (left cy)))
  obtain ⟨y,hy,edge⟩:=compact_slice_component_reaches_frontier isClosed_closure (isCompact_closedBall c r) xc xr cross
  let K:=Subtype.val '' connectedComponent p
  refine ⟨K,isClosed_connectedComponent.isCompact.image continuous_subtype_val,isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,⟨p,mem_connectedComponent,rfl⟩,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩;exact z.property
  · refine ⟨y.val,⟨y,hy,rfl⟩,?_⟩
    exact mem_sphere.mp (frontier_closedBall_subset_sphere edge)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_connected_set_meeting_the_exterior_of_a_ball_has_a_compact_connected_piece_of_its_own_closure_joining_its_mark_to_the_actual_sphere
