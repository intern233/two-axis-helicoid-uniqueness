import TwoAxisHelicoid.PaperNoNoncentralAffineFlatFaceOfAnyOrdinaryUnmarkedBlowdownCanBoundAnOpenHeightGapContainingRegularMaterial
import TwoAxisHelicoid.PaperOnEveryUnmarkedRawBlowdownAnyActualPositiveSupportForcesNonzeroFlatHeightsAndTheirGenuineCurvatureSingularitiesArbitrarilyCloseToItsCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Metric Topology Function InnerProductSpace
open scoped RealInnerProductSpace
theorem every_positive_regular_support_height_of_an_arbitrary_unmarked_blowdown_is_a_true_flat_height {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n x:E3}
    (central:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n):
    IsFlatBlowdownPlane D.atlas n (inner ℝ x n):=by
  by_contra nf
  let h:=inner ℝ x n
  let T:Set ℝ:={t:ℝ | IsFlatBlowdownPlane D.atlas n t}∩Iic h
  obtain ⟨t,ht,ft,_⟩:=D.any_positive_support_point_of_an_unmarked_original_blowdown_forces_genuine_positive_singular_flat_heights_arbitrarily_close_to_zero central xr.1 xp h xp
  have tm:t∈T:=⟨ft,ht.2.le⟩
  have bd:BddAbove T:=⟨h,fun _ hy=>hy.2⟩
  have closed:IsClosed T:=(the_heights_of_the_actual_flat_planes_of_a_true_original_blowdown_form_a_closed_subset_of_the_real_line s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside central.1).inter isClosed_Iic
  let c:=sSup T
  have cm:c∈T:=closed.csSup_mem ⟨t,tm⟩ bd
  have pos:0<c:=ht.1.trans_le (le_csSup bd tm)
  have small:c<h:=lt_of_le_of_ne cm.2 (fun eq=>nf (show IsFlatBlowdownPlane D.atlas n h from eq ▸ (show IsFlatBlowdownPlane D.atlas n c from cm.1)))
  let E:RecenteredEndLimit s a:=⟨D,c • n⟩
  have off:inner ℝ E.center n=c:=by change inner ℝ (c • n) n=c;rw [real_inner_smul_left,real_inner_self_eq_norm_sq,central.1];ring
  have face:E.flatPlane n 0:=by change IsFlatBlowdownPlane D.atlas n (0+inner ℝ E.center n);rw [zero_add,off];exact cm.1
  have height:inner ℝ (x-E.center) n=h-c:=by rw [inner_sub_left,off]
  have reg:x-E.center∈E.L\E.P:=by change x-E.center+E.center∈D.L\D.P; rwa [sub_add_cancel]
  apply E.in_the_true_relative_coordinates_at_any_noncentral_flat_face_an_actual_positive_regular_leaf_cannot_lie_in_an_open_height_gap face rfl pos.ne' reg (height ▸ sub_pos.mpr small)
  intro b hb fb
  have fb':IsFlatBlowdownPlane D.atlas n (b+c):=by simpa only [RecenteredEndLimit.flatPlane,off] using fb
  have ub:b≤h-c:=hb.2.trans_eq height
  have mem:b+c∈T:=⟨fb',by change b+c≤h;linarith only [ub]⟩
  have no:b+c≤c:=le_csSup bd mem
  linarith only [hb.1,no]

theorem on_every_genuine_blowdown_of_an_unmarked_original_surface_every_height_attained_by_the_physical_support_carries_an_entire_affine_flat_plane {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(central:IsFlatBlowdownPlane D.atlas n 0):
    ∀x∈D.L,IsFlatBlowdownPlane D.atlas n (inner ℝ x n):=by
  intro x xl
  rcases eq_or_ne (inner ℝ x n) 0 with zero|nz
  · rwa [zero]
  by_cases xs:x∈D.P
  · exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed central x xs (fun e=>nz (e ▸ inner_zero_left _))
  rcases lt_or_gt_of_ne nz with neg|pos
  · have flip:IsFlatBlowdownPlane D.atlas (-n) 0:=by simpa only [neg_zero] using flat_plane_neg_normal D.atlas central
    have pos':0 < inner ℝ x (-n):=by rw [inner_neg_right];exact neg_pos.mpr neg
    have plane:=D.every_positive_regular_support_height_of_an_arbitrary_unmarked_blowdown_is_a_true_flat_height flip ⟨xl,xs⟩ pos'
    simpa only [neg_neg,inner_neg_right] using flat_plane_neg_normal D.atlas plane
  · exact D.every_positive_regular_support_height_of_an_arbitrary_unmarked_blowdown_is_a_true_flat_height central ⟨xl,xs⟩ pos
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.on_every_genuine_blowdown_of_an_unmarked_original_surface_every_height_attained_by_the_physical_support_carries_an_entire_affine_flat_plane
