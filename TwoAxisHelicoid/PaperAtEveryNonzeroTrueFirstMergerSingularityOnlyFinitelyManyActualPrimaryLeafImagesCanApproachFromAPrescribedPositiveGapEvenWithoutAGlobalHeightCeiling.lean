import TwoAxisHelicoid.PaperAllSufficientlyNearPositiveGapPointsAtAnyNonzeroFirstMergerSingularityReachThePrescribedNonflatHeightOnTheirOwnLeafInOneUniformlyBoundedDisk
import TwoAxisHelicoid.PaperEveryCompactPhysicalWindowOfNonflatHeightsInAFirstMergerMeetsOnlyFinitelyManyGenuinePrimaryLeaves
import TwoAxisHelicoid.PaperNormalPlaneProjectionEstimates
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Finitely many actual leaf images cover the regular points sufficiently near
an original nonzero singularity on the positive side of the chosen gap. -/
theorem only_finitely_many_actual_first_merger_leaf_images_can_approach_a_nonzero_singularity_through_a_given_positive_gap_even_when_the_leaves_have_no_height_bound :
    ∃ε>0,∀{s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){w n:E3},
    w∈D.P → w≠0 → IsFlatBlowdownPlane D.atlas n 0 → ∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν →
    ∀c>0,(∀d∈Ioc (0:ℝ) c,¬IsFlatBlowdownPlane D.atlas n d) →
    ∀r>0,r≤‖w‖/2 →
    (D.atlas.leaf '' {x:E3|x∈D.L\D.P ∧ dist x w<ε*r ∧ inner ℝ x n∈Ioo (0:ℝ) c}).Finite := by
  classical
  obtain ⟨ε,ep,all⟩:=every_primary_leaf_entering_a_uniformly_small_ball_at_a_nonzero_original_singularity_from_a_positive_gap_hits_the_prescribed_nonflat_height_in_one_fixed_projected_disk
  refine ⟨ε,ep,?_⟩
  intro s o a D w n ws nz flat ν normal c cp gap r rp far
  obtain ⟨P,pn,split,_⟩:=complex_projection_normal_plane_estimates n flat.1
  obtain ⟨B,_,capture⟩:=all D ws nz flat normal P pn split c cp gap r rp far
  let K:=closedBall (0:E3) (B+|c|) ∩ {z:E3|inner ℝ z n=c}
  have hcont:Continuous (fun z:E3=>inner ℝ z n):=continuous_id.inner continuous_const
  have compact:IsCompact K:=(isCompact_closedBall _ _).inter_right (isClosed_eq hcont continuous_const)
  have nc':¬IsFlatBlowdownPlane D.atlas n c:=gap c ⟨cp,le_rfl⟩
  have reg(v:E3)(vk:v∈K∩D.L):v∉D.P:=by
    intro vs
    have h:inner ℝ v n=c:=vk.1.2
    have nz:v≠0:=by rintro rfl;rw [inner_zero_left] at h;exact cp.ne' h.symm
    exact nc' (h ▸ a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat v vs nz)
  have fin:=finitely_many_actual_first_merger_leaf_images_meet_a_compact_window_containing_only_nonflat_regular_support D flat normal compact reg (fun _ hx=>by rw [show inner ℝ _ n=c from hx.1.2];exact nc')
  apply fin.subset
  rintro _ ⟨x,⟨xr,near,within⟩,rfl⟩
  obtain ⟨v,vl,vh,vr⟩:=capture x xr near within
  have vK:v∈K:=⟨mem_closedBall_zero_iff.mpr ((split v).trans (by rw [vh];exact add_le_add vr le_rfl)),vh⟩
  refine ⟨v,⟨vK,(D.atlas.leaf_subset_regular xr vl).1⟩,?_⟩
  exact (D.atlas.leaf_eq_or_disjoint v x).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) vl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.only_finitely_many_actual_first_merger_leaf_images_can_approach_a_nonzero_singularity_through_a_given_positive_gap_even_when_the_leaves_have_no_height_bound
