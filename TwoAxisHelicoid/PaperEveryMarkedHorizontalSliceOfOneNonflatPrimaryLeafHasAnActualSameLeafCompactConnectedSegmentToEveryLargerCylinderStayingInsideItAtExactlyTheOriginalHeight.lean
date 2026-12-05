import TwoAxisHelicoid.PaperInEveryBoundedProjectionCylinderTheMarkedComponentOfAConnectedHorizontalSpatialSliceReachesTheExactOuterCircleAtTheSameHeight
import TwoAxisHelicoid.PaperTheIntrinsicPhysicalDiskOfAnyActualPrimaryLeafThroughANonflatHeightIsProperOverEveryCompactFamilyOfEntirelyNonflatHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- Spatial closure cannot change the individual primary leaf at the
nonflat height of a fixed mark. Consequently the compact connected
segment is fully realized in that very primary leaf, reaches the exact
cylinder, and stays inside it from the prescribed mark. -/
theorem every_connected_horizontal_slice_of_one_true_nonflat_primary_leaf_reaching_beyond_a_cylinder_has_a_compact_connected_piece_through_its_given_mark_reaching_the_cylinder_on_that_same_actual_leaf
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n y:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(yr:y∈D.L\D.P)(gap:¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n))
    (w x:E3)(Γ:Set E3)(conn:IsConnected Γ)(px:x∈Γ)(leaf:Γ⊆D.atlas.leaf y)(level:∀u∈Γ,inner ℝ u n=inner ℝ x n):
    let P:=concentrationPlaneProjection flat.1
    ∀ρ:ℝ,‖P (x-w)‖≤ρ → (∃z∈Γ,ρ<‖P (z-w)‖) →
    ∃K:Set E3,IsCompact K ∧ IsConnected K ∧ x∈K ∧ K⊆closure Γ ∧ K⊆D.atlas.leaf y ∧
      (∀z∈K,inner ℝ z n=inner ℝ x n ∧ ‖P (z-w)‖≤ρ) ∧ ∃z∈K,‖P (z-w)‖=ρ := by
  intro P ρ seed escape
  let U:={v:E3|¬IsFlatBlowdownPlane D.atlas n (inner ℝ n v)}
  obtain ⟨_,closed,_⟩:=D.the_physical_disk_of_any_actual_leaf_through_a_nonflat_height_is_closed_at_all_nonflat_heights_and_is_proper_over_all_compact_subsets_of_their_union flat yr (by rw [real_inner_comm y n];exact gap)
  change closure (D.atlas.leaf y) ∩ U=D.atlas.leaf y at closed
  have xu:x∈U:=(show x∈closure (D.atlas.leaf y) ∩ U from by rw [closed];exact leaf px).2
  obtain ⟨K,kc,kp,inK,cl,horiz,reach⟩:=a_marked_connected_horizontal_spatial_slice_reaching_the_exterior_of_a_projected_cylinder_has_one_compact_connected_piece_in_its_own_closure_reaching_that_exact_cylinder flat.1 w x Γ conn px level seed escape
  refine ⟨K,kc,kp,inK,cl,?_,horiz,reach⟩
  intro z hz
  rw [←closed]
  refine ⟨closure_mono leaf (cl hz),?_⟩
  have h:inner ℝ n z=inner ℝ n x:=(real_inner_comm z n).trans ((horiz z hz).1.trans (real_inner_comm n x))
  change ¬IsFlatBlowdownPlane D.atlas n (inner ℝ n z)
  rwa [h]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_connected_horizontal_slice_of_one_true_nonflat_primary_leaf_reaching_beyond_a_cylinder_has_a_compact_connected_piece_through_its_given_mark_reaching_the_cylinder_on_that_same_actual_leaf
