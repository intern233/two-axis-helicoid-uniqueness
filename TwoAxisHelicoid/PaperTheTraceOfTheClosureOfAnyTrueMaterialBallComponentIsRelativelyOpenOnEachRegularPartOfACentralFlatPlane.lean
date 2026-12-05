import TwoAxisHelicoid.PaperTheSpatialTraceOfAnySaturatedMaterialClassInABallPropagatesThroughEachRegularPointOfAGenuineCentralBlowdownPlane
import TwoAxisHelicoid.PaperSameDetachedFirstMergerComponentInAllCentralSlices
import TwoAxisHelicoid.RegularBallComponentBoundary

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Inside an observed ball a connected part of an embedded image meeting the
closure of a component already belongs to the component itself. -/
theorem the_closure_of_one_material_ball_component_contains_every_connected_piece_of_the_observed_image_it_meets_inside_the_ball
    {M:Type*}[TopologicalSpace M][LocallyConnectedSpace M]
    {Y:M→E3}(emb:Topology.IsEmbedding Y)(p:M)(b:ℝ)(U:Set E3)
    (con:IsPreconnected U)(ballroom:U⊆ball 0 b)(inImage:U⊆range Y)
    (meets:(U∩Y '' closure (connectedComponentIn (Y ⁻¹' ball 0 b) p)).Nonempty):
    U⊆Y '' closure (connectedComponentIn (Y ⁻¹' ball 0 b) p):=by
  let W:=Y ⁻¹' ball 0 b
  let C:=connectedComponentIn W p
  obtain ⟨x,hx,q,qc,eq⟩:=meets
  have qU:q∈Y ⁻¹' U:=show Y q∈U from eq.symm ▸ hx
  have qC:q∈C:=by
    by_contra miss
    have boundary:q∈frontier C:=⟨qc,fun h=>miss (interior_subset h)⟩
    have level:=component_frontier_lies_on_level (emb.continuous.dist (continuous_const (y:=(0:E3)))) boundary
    exact ((ballroom qU):dist (Y q) 0<b).ne level
  have pre:IsPreconnected (Y ⁻¹' U):=emb.isInducing.isPreconnected_image.mp (by rwa [image_preimage_eq_of_subset inImage])
  have room:Y ⁻¹' U⊆W:=fun _ h=>ballroom h
  intro y hy
  obtain ⟨v,ev⟩:=inImage hy
  have vc:v∈connectedComponentIn W q:=pre.subset_connectedComponentIn qU room (show Y v∈U from ev.symm ▸ hy)
  exact ⟨v,subset_closure ((connectedComponentIn_eq qC) ▸ vc),ev⟩

/-- Both the core and the initially detached marked point may be used as centers.
The local trace conclusion is uniform over this choice of material component. -/
theorem every_true_ball_component_trace_in_a_first_merger_is_relatively_open_on_the_regular_central_disk
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0)(p:ℕ→s.carrier)(b:ℝ):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let W:=fun i=>Y i '' closure (connectedComponentIn ((Y i) ⁻¹' ball 0 b) (p i))
    ∀x∈materialSetTrace D.l W,‖x‖<b→inner ℝ x m=0→x∉D.P→
      ∃t>0,∀y∈ball x t,inner ℝ y m=0→y∈materialSetTrace D.l W:=by
  intro Y W x trace xb level reg
  let _:LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  apply a_material_class_saturated_inside_an_open_ball_has_relatively_open_trace_on_every_regular_central_flat_plane
    s normal D.finer D.atlas D.regular D.hits D.outside flat W (fun i=>image_subset_range _ _) _ trace xb level reg
  intro i
  have emb:Topology.IsEmbedding (coordinateToEuclidean ∘ s.position):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  have ze:Topology.IsEmbedding (Y i):=(Homeomorph.smul (Units.mk0 (a i) (D.atlas.positive i).ne')).isEmbedding.comp emb
  exact the_closure_of_one_material_ball_component_contains_every_connected_piece_of_the_observed_image_it_meets_inside_the_ball ze (p i) b
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_closure_of_one_material_ball_component_contains_every_connected_piece_of_the_observed_image_it_meets_inside_the_ball
#print axioms TwoAxisHelicoid.Paper.every_true_ball_component_trace_in_a_first_merger_is_relatively_open_on_the_regular_central_disk
