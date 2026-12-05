import TwoAxisHelicoid.PaperOnEveryUnmarkedRawBlowdownAnyActualPositiveSupportForcesNonzeroFlatHeightsAndTheirGenuineCurvatureSingularitiesArbitrarilyCloseToItsCentralPlane
import TwoAxisHelicoid.PaperEveryGenuineBlowdownOfEveryUnmarkedSurfaceHasANonzeroSingularityOrASingleLeafAvoidingAllOfItsFlatPlanes
import TwoAxisHelicoid.PaperAWholeOpenPortionOfAnUnmarkedBlowdownConfinedToAnAffinePlaneIsRegularAwayFromTheOriginAndHasThatPlaneNormal
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Filter Function Metric Topology
open scoped RealInnerProductSpace
theorem in_every_genuine_raw_blowdown_of_every_unmarked_surface_one_orientation_of_each_central_plane_has_distinct_positive_flat_levels_with_unique_actual_singularities_arbitrarily_near_zero {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0):
    ∃m:E3,(m=n ∨ m= -n) ∧ IsFlatBlowdownPlane D.atlas m 0 ∧ ∀δ>0,∃b∈Ioo (0:ℝ) δ,IsFlatBlowdownPlane D.atlas m b ∧ ∃!w:E3,w∈D.P ∧ inner ℝ w m=b:=by
  have off:∃x∈D.L,inner ℝ x n≠0:=by
    by_contra! all
    obtain ⟨z,zs,nz⟩|⟨x,xr,missing,_⟩:=every_actual_blowdown_of_every_original_unmarked_surface_has_a_nonzero_singularity_or_an_entire_single_nonplanar_leaf_avoiding_every_flat_plane s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside
    · obtain ⟨reg,_⟩:=local_affine_planarity_of_actual_support_at_a_nonzero_point_excludes_singularity_and_fixes_its_normal s D.shrinks D.atlas D.singular D.outside (D.inside zs) nz flat.1 univ_mem (fun y yl _=>all y yl)
      exact reg.2 zs
    · exact (missing x (D.atlas.mem_leaf_self x)).2 n 0 flat (all x xr.1)
  obtain ⟨x,xl,nz⟩:=off
  obtain ⟨m,dir,face,pos⟩:∃m:E3,(m=n ∨ m= -n) ∧ IsFlatBlowdownPlane D.atlas m 0 ∧ 0< inner ℝ x m:=by
    rcases lt_or_gt_of_ne nz with h|h
    · exact ⟨-n,Or.inr rfl,by simpa only [neg_zero] using flat_plane_neg_normal D.atlas flat,by simpa only [inner_neg_right,neg_pos] using h⟩
    · exact ⟨n,Or.inl rfl,flat,h⟩
  obtain ⟨core,_⟩:=paper_has_positive_curvature s
  have uniq:=(in_every_unmarked_original_blowdown_every_flat_height_is_a_singular_height_and_each_nonzero_flat_plane_has_exactly_one_curvature_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside core D.lClosed D.origin face).2
  refine ⟨m,dir,face,?_⟩
  intro δ dp
  obtain ⟨b,bh,bf,_⟩:=D.any_positive_support_point_of_an_unmarked_original_blowdown_forces_genuine_positive_singular_flat_heights_arbitrarily_close_to_zero face xl pos δ dp
  exact ⟨b,bh,bf,uniq b bh.1.ne' bf⟩
theorem every_genuine_unmarked_raw_surface_limit_has_a_curvature_singularity_away_from_the_origin {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a):∃w∈D.P,w≠0:=by
  obtain ⟨n,flat,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside
  obtain ⟨m,_,_,levels⟩:=D.in_every_genuine_raw_blowdown_of_every_unmarked_surface_one_orientation_of_each_central_plane_has_distinct_positive_flat_levels_with_unique_actual_singularities_arbitrarily_near_zero flat
  obtain ⟨b,bi,_,⟨w,⟨ws,wh⟩,_⟩⟩:=levels 1 zero_lt_one
  exact ⟨w,ws,by intro e;rw [e,inner_zero_left] at wh;linarith only [wh,bi.1]⟩
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.in_every_genuine_raw_blowdown_of_every_unmarked_surface_one_orientation_of_each_central_plane_has_distinct_positive_flat_levels_with_unique_actual_singularities_arbitrarily_near_zero
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_genuine_unmarked_raw_surface_limit_has_a_curvature_singularity_away_from_the_origin
