import TwoAxisHelicoid.PaperAClosedTraceMeetingAConnectedArmAcrossACentralPlanarDiskPropagatesAcrossTheWholeDiskWhenOnlyFinitelyManyInteriorPointsAreExceptional
import TwoAxisHelicoid.PaperTheTraceOfTheClosureOfAnyTrueMaterialBallComponentIsRelativelyOpenOnEachRegularPartOfACentralFlatPlane
import TwoAxisHelicoid.PaperPhysicalSpatialLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- In every genuine raw blowdown, at every positive observation radius, the
component containing any fixed material basepoint accumulates on the whole closed disk
of each central flat plane. The point need not lie on a marked axis or on a chosen end. -/
theorem in_every_genuine_raw_unmarked_blowdown_the_component_containing_each_fixed_core_point_has_the_whole_closed_central_planar_disk_in_its_spatial_trace
    (s:PaperSurface)(core:s.carrier)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0)){S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V→
      surfaceCurvatureScale (fun p=>a i • s.position p) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0){b:ℝ}(bp:0<b):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let C:=fun i=>connectedComponentIn ((Y i) ⁻¹' ball 0 b) core
    ∀x:E3,‖x‖≤b→inner ℝ x m=0→x∈materialSetTrace l (fun i=>Y i '' closure (C i)):=by
  intro Y C
  let X:=coordinateToEuclidean ∘ s.position
  have ct(i):Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  let F:HelicoidSpatialFrame:=⟨referencePlaneFrameMap flat.1,referencePlaneFrameMap_orthogonal flat.1,0⟩
  have level(x:E3):blowdownFrameLinearHeight F x=inner ℝ x m:=by
    change referencePlaneFrameMap flat.1 (surfaceCartesianEquiv x) 2=_
    rw [referencePlaneFrameMap_apply,surfaceEuclidean_toCartesian];exact real_inner_comm _ _
  obtain ⟨p,arms⟩:=actual_core_level_arms_at_every_radius s core A.positive sh F bp
  have lim:Tendsto (fun i=>Y i p) (l:Filter ℕ) (𝓝 0):=by
    change Tendsto (fun i=>a i • coordinateToEuclidean (s.position p)) (l:Filter ℕ) (𝓝 0)
    simpa only [zero_smul] using (sh.mono_left finer).smul_const (coordinateToEuclidean (s.position p))
  obtain ⟨K,_,con,zero,sub,reach⟩:=compact_connected_slice_in_the_trace_of_one_material_class l Y ct
    (fun i=>closure (C i)) (fun _=>p) lim (blowdownFrameLinearHeight F) b (finer arms)
  obtain ⟨u,v,finite⟩:=every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities s finer sh A blow regular hits outside flat
  apply one_connected_arm_in_a_closed_trace_and_pointwise_regular_plane_continuation_force_the_entire_closed_central_disk_into_the_trace flat.1 bp (materialSetTrace_closed _ _) finite con zero
    (fun z hz=>(level z).symm.trans (show blowdownFrameLinearHeight F z=0 from (sub hz).1.2)) (fun _ hz=>(sub hz).2) reach
  let _:LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  apply a_material_class_saturated_inside_an_open_ball_has_relatively_open_trace_on_every_regular_central_flat_plane
    s normal finer A regular hits outside flat _ (fun i=>image_subset_range _ _)
  intro i
  have emb:Topology.IsEmbedding X:=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding
  have ze:Topology.IsEmbedding (Y i):=(Homeomorph.smul (Units.mk0 (a i) (A.positive i).ne')).isEmbedding.comp emb
  exact the_closure_of_one_material_ball_component_contains_every_connected_piece_of_the_observed_image_it_meets_inside_the_ball ze core b
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_every_genuine_raw_unmarked_blowdown_the_component_containing_each_fixed_core_point_has_the_whole_closed_central_planar_disk_in_its_spatial_trace
