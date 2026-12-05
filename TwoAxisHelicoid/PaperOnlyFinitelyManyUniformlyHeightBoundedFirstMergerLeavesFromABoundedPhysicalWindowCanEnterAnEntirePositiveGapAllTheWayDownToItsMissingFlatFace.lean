import TwoAxisHelicoid.PaperEveryPrimaryLeafAtANonflatRegularHeightOfAFirstMergerMeetsEveryLargerSphereAtItsOwnExactHeight
import TwoAxisHelicoid.PaperOnEachExteriorCylinderOfABoundedPrimaryGapLeafTheActualAngularTraceReachesEveryHigherNonflatHeightBeforeTheFirstBoundaryPlane
import TwoAxisHelicoid.PaperEveryCompactPhysicalWindowOfNonflatHeightsInAFirstMergerMeetsOnlyFinitelyManyGenuinePrimaryLeaves
import TwoAxisHelicoid.PaperEveryFarPointOfABoundedHeightSingleLeafInAnUnmarkedBlowdownBeginsAnEntireOutwardLogarithmicHalfPlaneSheet
set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Finiteness holds even as the test points approach the singular
boundary face. A circle in a single fixed compact window intercepts
every bounded leaf at one fixed interior height. -/
theorem in_a_first_merger_only_finitely_many_uniformly_height_bounded_actual_leaves_through_a_bounded_spatial_window_can_meet_the_full_positive_gap_down_to_its_singular_face
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {c:ℝ}(cp:0<c)(gap:∀h∈Ioc (0:ℝ) c,¬IsFlatBlowdownPlane D.atlas n h)
    (B:ℝ){H:ℝ}(hp:0<H):
    (D.atlas.leaf '' {x:E3|x∈D.L\D.P ∧ ‖x‖≤B ∧ inner ℝ x n∈Ioo (0:ℝ) c ∧ ∀z∈D.atlas.leaf x,|inner ℝ z n|≤H}).Finite := by
  classical
  obtain ⟨nc,unit,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨m,P,fm,pn,split0,logs⟩:=every_bounded_height_single_leaf_of_an_arbitrary_original_blowdown_has_an_entire_outward_logarithmic_half_plane_through_every_far_seed
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc unit orth
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.marks.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside fm flat
  have sym(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by rcases parallel with rfl|neg;exact rfl;rw [neg,inner_neg_right,abs_neg]
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by simpa only [←sym v] using split0 v
  obtain ⟨R,_,lift⟩:=logs H hp
  obtain ⟨T,_,turn⟩:=every_exterior_angular_trace_of_a_bounded_first_merger_leaf_reaches_each_higher_height_before_any_genuine_flat_plane D flat normal P pn split hp
  let b:=max B (max T R+H+1)
  let K:=closedBall (0:E3) (b+|c|) ∩ {z:E3|inner ℝ z n=c}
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
  rintro _ ⟨x,⟨xr,xb,xh,bound⟩,rfl⟩
  have xg:=gap _ ⟨xh.1,xh.2.le⟩
  obtain ⟨y,yx,yh,yb⟩:=every_actual_regular_first_merger_leaf_at_a_nonflat_nonzero_height_reaches_every_larger_physical_sphere_at_its_own_height D flat normal xr xg b (xb.trans (le_max_left _ _))
  have yr:=D.atlas.leaf_subset_regular xr yx
  have eq:D.atlas.leaf y=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint y x).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) yx
  have upper:∀z∈D.atlas.leaf y,|inner ℝ z n|≤H:=eq ▸ bound
  have far:max T R<‖P y‖:=by
    have a0:=split y
    rw [yb] at a0
    have a1:max T R+H+1≤b:=le_max_right _ _
    linarith [bound y yx]
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image
    s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc unit orth flat yr (yh ▸ xg)
  obtain ⟨G,g0,fields⟩:=lift y yr ((le_max_right _ _).trans_lt far) (fun z hz=>by rw [sym];exact upper z hz) single
  obtain ⟨v,vy,height,rad⟩:=turn y yr ((le_max_left _ _).trans_lt far) upper c (yh ▸ xh.2) (fun h hh=>gap h ⟨lt_of_lt_of_le (yh ▸ xh.1) hh.1,hh.2⟩) G g0 (fun z=>(fields z).1) (fun z=>(fields z).2)
  have inside:v∈K:=by
    refine ⟨mem_closedBall_zero_iff.mpr ?_,height⟩
    calc ‖v‖≤‖P v‖+|inner ℝ v n|:=split v
         _≤b+|c|:=by rw [rad,height,←yb];exact add_le_add (pn y) le_rfl
  refine ⟨v,⟨inside,(D.atlas.leaf_subset_regular yr vy).1⟩,?_⟩
  exact ((D.atlas.leaf_eq_or_disjoint v y).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) vy).trans eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.in_a_first_merger_only_finitely_many_uniformly_height_bounded_actual_leaves_through_a_bounded_spatial_window_can_meet_the_full_positive_gap_down_to_its_singular_face
