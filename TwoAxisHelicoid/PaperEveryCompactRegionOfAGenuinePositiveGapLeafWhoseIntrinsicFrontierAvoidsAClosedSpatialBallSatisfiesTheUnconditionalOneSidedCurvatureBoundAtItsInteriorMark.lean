import TwoAxisHelicoid.PaperAnyCompactRelativelyIsolatedPositivePrimaryRegionTrapsEntireOriginalSphereCutDisksAndForcesAOneSidedCurvatureBoundAtItsMarkedRegularPoint
import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
import TwoAxisHelicoid.PaperThePrincipalCurvatureOfAnyPrimaryLeafAtItsRealSpatialPointEqualsTheCurvatureOfTheCanonicalAtlasPatchIndependentlyOfTheLeafBasePoint
import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- Every compact portion of a genuine positive leaf, including a Jordan disk with
arbitrary interior tangent planes, obeys the one-sided estimate when its intrinsic
frontier stays outside the specified physical ball. -/
theorem the_mark_of_every_compact_region_of_a_positive_gap_leaf_whose_intrinsic_frontier_avoids_the_entire_spatial_window_obeys_the_original_one_sided_disk_curvature_estimate
    {s:PaperSurface}{core:s.carrier}{a:ℕ → ℝ}(D:FirstMergerRawBlowdown s core a):
    ∃ε>0,∀{w n:E3}{r:ℝ},IsFlatBlowdownPlane D.atlas n 0 → inner ℝ w n=0 → 0<r → 3*r<‖w‖ →
      ∀{y:E3},∀yr:y∈D.L\D.P,0< inner ℝ y n → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      letI:=D.atlas.intrinsicLeafTopology yr
      letI:=D.atlas.intrinsicLeafChartedSpace yr
      ∀K:Set (IntrinsicBlowdownLeaf D.atlas y),IsCompact K →
      (∀z∈frontier K,3*r<dist z.position w) →
      ∀p∈K,dist p.position w<ε*r →
        surfaceCurvatureScale (IntrinsicBlowdownLeaf.cartesian D.atlas) p≤r⁻¹:=by
  obtain ⟨ε,ep,bound⟩:=any_compact_primary_piece_relatively_open_throughout_a_spatial_window_and_above_its_center_plane_controls_the_actual_principal_curvature_of_every_nearby_mark_on_that_piece D
  refine ⟨ε,ep,?_⟩
  intro w n r flat wh rp far y yr positive gap
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  intro K ck edge p pk near
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr gap
  have side:∀z∈D.atlas.leaf y,0< inner ℝ z n:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr positive.ne' with pos|neg
    · exact pos
    · exact (positive.not_gt (neg y (D.atlas.mem_leaf_self y))).elim
  have cx:Continuous X:=D.atlas.intrinsicLeaf_position_continuous yr
  have loc:∀z∈(X '' K)∩closedBall w (3*r),∀ᶠ v in 𝓝 z,v∈D.L → v∈X '' K:=by
    rintro z ⟨⟨q,qk,rfl⟩,close⟩
    have iq:q∈interior K:=by
      by_contra h
      exact (edge q ⟨subset_closure qk,h⟩).not_ge (mem_closedBall.mp close)
    have qr:=D.atlas.leaf_subset_regular yr q.mem_leaf
    let P:=D.atlas.patches q.position qr
    let V:={b:ℂ|∃ k∈interior K,k.position=coordinateToEuclidean (P.position b)}
    have oi:IsOpen (interior K):=isOpen_interior
    have nb:V∈𝓝 (0:ℂ):=oi q iq
    filter_upwards [single_sheet_actual_patch_fills_nearby_support D.finer D.atlas qr (D.regular _ qr.2) D.hits N nc nu no (single _ q.mem_leaf) P nb] with v hv
    intro vl
    obtain ⟨b,⟨k,ik,eq⟩,rfl⟩:=hv vl
    exact ⟨k,interior_subset ik,eq⟩
  let pr:=D.atlas.leaf_subset_regular yr p.mem_leaf
  have lim:=bound flat.1 rp far (ck.image cx) (by
    rintro z ⟨q,_,rfl⟩
    rw [inner_sub_left,wh,sub_zero]
    exact side _ q.mem_leaf) loc pr ⟨p,pk,rfl⟩ near
  have eq:=primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas yr p
  have eq':=primary_leaf_principal_curvature_is_the_canonical_spatial_patch_curvature_at_each_of_its_points D.atlas pr ⟨p.position,D.atlas.mem_leaf_self p.position⟩
  exact eq.le.trans (eq'.symm.le.trans lim)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_mark_of_every_compact_region_of_a_positive_gap_leaf_whose_intrinsic_frontier_avoids_the_entire_spatial_window_obeys_the_original_one_sided_disk_curvature_estimate
