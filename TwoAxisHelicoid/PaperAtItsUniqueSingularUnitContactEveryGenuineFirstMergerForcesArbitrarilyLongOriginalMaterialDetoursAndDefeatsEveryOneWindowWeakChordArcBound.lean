import TwoAxisHelicoid.PaperOnTheCentralPlaneOfEveryGenuineFirstMergerEveryPairOfPrescribedSpatialPointsRealizesTheEntireRealLineOfTrueOriginalCompanionHeightDifferences
import TwoAxisHelicoid.PaperOneLocalWeakChordArcWindowAlongAnyCofinalSubfamilyAtEachNonzeroFlatFacePointAlreadyExcludesBoundedNonflatLeavesOfAnUnmarkedOriginalBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Even a single cofinal weak chord-arc window at the specified unit
singularity is incompatible with the actual first-merger configuration. -/
theorem each_first_merger_forces_unbounded_local_material_detours_and_has_no_frequent_bounded_component_path_window_at_its_unique_singular_unit_contact
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0){w:E3}(ws:w∈D.P)(wl:inner ℝ w m=0)(wu:‖w‖=1):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    UnboundedLocalMaterialDetoursAt X (D.l:Filter ℕ) w ∧
      ¬HasOneLocalBoundedComponentPathWindow X (D.l:Filter ℕ) w := by
  intro X
  obtain ⟨K,Y,_,kc,_,_,_,law,pairs⟩:=on_every_central_plane_of_every_actual_first_merger_all_original_companion_height_differences_are_realized_at_every_prescribed_pair_of_spatial_points D flat
  have wn:w≠0:=norm_ne_zero_iff.mp (by rw [wu];norm_num)
  have bad:=all_real_coincident_point_companion_gaps_at_a_nonzero_singularity_force_unbounded_material_detours_inside_every_arbitrarily_small_connected_spatial_ball s flat.1 kc (Y:=Y) (fun p u off dx=>⟨(law p u off dx).1,fun v=>((law p u off dx).2 v).2.le⟩) D.marks.positive D.marks.shrinks D.finer wn (D.singular w ws) (pairs w wl w wl)
  exact ⟨bad,fun window=>one_frequent_bounded_component_path_window_at_a_genuine_nonzero_singularity_precludes_unbounded_local_material_detours s D.marks.positive D.marks.shrinks D.finer wn (D.singular w ws) window bad⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_first_merger_forces_unbounded_local_material_detours_and_has_no_frequent_bounded_component_path_window_at_its_unique_singular_unit_contact
