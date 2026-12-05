import TwoAxisHelicoid.PaperACompactPortionOfTheActualPrimarySupportWhichIsRelativelyOpenOnASpatialWindowAboutANonzeroSingularityMustContainTheSingularityIfAnyOfItsPointsIsSufficientlyNear
import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- A compact part of a single primary leaf cannot come close to any nonzero true
singularity without its intrinsic frontier coming into the prescribed spatial ball. -/
theorem every_compact_region_of_any_nonflat_primary_leaf_which_approaches_a_nonzero_true_singularity_has_an_intrinsic_frontier_point_within_the_larger_physical_ball :
    ∃ε>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a),
      ∀{w n:E3},w∈D.P → w≠0 → IsFlatBlowdownPlane D.atlas n 0 →
      ∀{r:ℝ},0<r → r≤‖w‖/2 →
      ∀{y:E3},∀yr:y∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      letI:=D.atlas.intrinsicLeafTopology yr
      ∀K:Set (IntrinsicBlowdownLeaf D.atlas y),IsCompact K →
      ∀p∈K,dist p.position w<ε*r → ∃z∈frontier K,dist z.position w≤r:=by
  classical
  obtain ⟨ε,ep,force⟩:=at_any_nonzero_original_singularity_every_compact_portion_of_true_limit_support_relatively_open_in_a_closed_ball_that_reaches_its_smaller_ball_must_contain_the_singularity
  refine ⟨ε,ep,?_⟩
  intro s core a D w n ws nz flat r rp far y yr gap
  let _:=D.atlas.intrinsicLeafTopology yr
  intro K ck p pk near
  by_contra! outside
  have edge:∀z∈frontier K,¬ dist z.position w≤r:=fun z hz=>(outside z hz).not_ge
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr gap
  have cx:Continuous X:=D.atlas.intrinsicLeaf_position_continuous yr
  have loc:∀z∈(X '' K)∩closedBall w r,∀ᶠ v in 𝓝 z,v∈D.L → v∈X '' K:=by
    rintro z ⟨⟨q,qk,rfl⟩,close⟩
    have iq:q∈interior K:=by
      by_contra h
      exact edge q ⟨subset_closure qk,h⟩ (mem_closedBall.mp close)
    have qr:=D.atlas.leaf_subset_regular yr q.mem_leaf
    let P:=D.atlas.patches q.position qr
    let V:={b:ℂ|∃ k∈interior K,k.position=coordinateToEuclidean (P.position b)}
    have oi:IsOpen (interior K):=isOpen_interior
    have nb:V∈𝓝 (0:ℂ):=oi q iq
    filter_upwards [single_sheet_actual_patch_fills_nearby_support D.finer D.atlas qr (D.regular _ qr.2) D.hits N nc nu no (single _ q.mem_leaf) P nb] with v hv
    intro vl
    obtain ⟨b,⟨k,ik,eq⟩,rfl⟩:=hv vl
    exact ⟨k,interior_subset ik,eq⟩
  have pr:=D.atlas.leaf_subset_regular yr p.mem_leaf
  obtain ⟨q,_,eq⟩:=force D ws nz rp far (ck.image cx) loc pr.1 ⟨p,pk,rfl⟩ near
  change q.position=w at eq
  exact (D.atlas.leaf_subset_regular yr q.mem_leaf).2 (eq.symm ▸ ws)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_compact_region_of_any_nonflat_primary_leaf_which_approaches_a_nonzero_true_singularity_has_an_intrinsic_frontier_point_within_the_larger_physical_ball
