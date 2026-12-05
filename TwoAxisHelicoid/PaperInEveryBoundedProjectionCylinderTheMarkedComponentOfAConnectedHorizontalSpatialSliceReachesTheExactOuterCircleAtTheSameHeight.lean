import TwoAxisHelicoid.PaperEveryMarkedConnectedSpatialSetMeetingTheOutsideOfABallContainsInItsClosureOneCompactConnectedPieceThroughTheMarkedPointReachingExactlyThatBallsSphere
import TwoAxisHelicoid.PaperEveryRegularPointOfAnyTrueSecondarySingularPlaneHasUniformExactOriginalProjectionDisksThroughAllMaterialSeedsInItsEntireSufficientlyThinTube
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- A compact horizontal continuum in the fixed projected cylinder
survives in the spatial closure of the given connected level set.
The projection is an isometry of the affine level onto its plane. -/
theorem a_marked_connected_horizontal_spatial_slice_reaching_the_exterior_of_a_projected_cylinder_has_one_compact_connected_piece_in_its_own_closure_reaching_that_exact_cylinder
    {n:E3}(un:‖n‖=1)(w x:E3)(C:Set E3)(conn:IsConnected C)(cx:x∈C)
    (horizontal:∀v∈C,inner ℝ v n=inner ℝ x n){ρ:ℝ}:
    let P:=concentrationPlaneProjection un
    ‖P (x-w)‖≤ρ → (∃z∈C,ρ<‖P (z-w)‖) →
    ∃K:Set E3,IsCompact K ∧ IsConnected K ∧ x∈K ∧ K⊆closure C ∧
      (∀z∈K,inner ℝ z n=inner ℝ x n ∧ ‖P (z-w)‖≤ρ) ∧ ∃z∈K,‖P (z-w)‖=ρ := by
  intro P inC outside
  let J:=concentrationPlaneInclusion un
  let V:=fun u:ℂ=>x+J (u-P x)
  have cv:Continuous V:=continuous_const.add (J.continuous.comp (continuous_id.sub continuous_const))
  have pv(u:ℂ):P (V u)=u:=by change P (x+J _)=_;rw [P.map_add,(concentrationPlaneProjection_properties un).1];abel
  have hv(u:ℂ):inner ℝ (V u) n=inner ℝ x n:=by
    have per:inner ℝ (J (u-P x)) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates un) _).property
    change inner ℝ (x+J _) n=_
    rw [inner_add_left,per,add_zero]
  have id(z:E3)(hz:z∈C):V (P z)=z:=plane_projection_and_height_separate_points un (pv _) ((hv _).trans (horizontal z hz).symm)
  have pr(z:E3):dist (P z) (P w)=‖P (z-w)‖:=by rw [dist_eq_norm,P.map_sub]
  obtain ⟨endp,esc,far⟩:=outside
  obtain ⟨Q,cq,kq,mark,within,v,iv,edge⟩:=a_connected_set_meeting_the_exterior_of_a_ball_has_a_compact_connected_piece_of_its_own_closure_joining_its_mark_to_the_actual_sphere
    (conn.isPreconnected.image P P.continuous.continuousOn) (P w) (P x) (mem_image_of_mem _ cx) ((pr x).symm ▸ inC) ⟨P endp,mem_image_of_mem _ esc,(pr endp).symm ▸ far⟩
  have inc:V '' (P '' C)⊆C:=by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rwa [id z hz]
  refine ⟨V '' Q,cq.image cv,kq.image V cv.continuousOn,⟨P x,mark,id x cx⟩,?_,?_,V v,mem_image_of_mem _ iv,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact closure_mono inc (image_closure_subset_closure_image cv (mem_image_of_mem _ (within hu).1))
  · rintro _ ⟨u,hu,rfl⟩
    refine ⟨hv u,?_⟩
    rw [←pr,pv]
    exact (within hu).2
  · rwa [←pr,pv]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_marked_connected_horizontal_spatial_slice_reaching_the_exterior_of_a_projected_cylinder_has_one_compact_connected_piece_in_its_own_closure_reaching_that_exact_cylinder
