import TwoAxisHelicoid.PaperInEveryGenuineUnmarkedOriginalLimitEveryAdditionalCentralCurvatureSingularityForcesRegularNonplanarMaterialAtEverySufficientlySmallNonzeroHeightInsideEachBallInOneOpenTwoSidedFlatHeightGap
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralHorizontalNormalization

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Even the central fiber, which contains the collapsed genus, consists
exactly of the origin. No axis, curvature bound, or asymptotic model is assumed. -/
theorem RawEndLimit.the_actual_curvature_singular_set_meets_its_true_central_plane_exactly_at_the_collapsed_topological_core
    {s:PaperSurface} {a:ℕ→ℝ} (D:RawEndLimit s a) {m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0) :
    ∀w∈D.P,inner ℝ w m=0 ↔ w=0 := by
  intro w ws
  refine ⟨?_,fun eq=>by rw [eq,inner_zero_left]⟩
  intro wh
  by_contra nz
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨_,core,_⟩ := (D.hits 0 (D.inside D.origin) Set.univ Filter.univ_mem).exists
  obtain ⟨δ,dp,acute⟩:=any_additional_central_singularity_of_an_unmarked_original_blowdown_fills_a_two_sided_open_flat_height_gap_with_regular_material_inside_each_of_its_spatial_balls s core D flat ws nz wh 1 zero_lt_one
  obtain ⟨_,_,x,xr,_,xh⟩:=acute δ (by simpa only [abs_of_pos dp] using dp) (by rw [abs_of_pos dp])
  apply D.at_any_basal_singularity_of_a_raw_blowdown_a_positive_primary_leaf_without_an_intervening_flat_height_is_impossible_by_its_actual_recurrent_physical_conjugate flat normal D.origin (inner_zero_left _) xr (dp.trans_eq xh.symm)
  intro t ht
  rw [xh] at ht
  exact (acute t (by rw [abs_of_pos ht.1]; exact ht.1) (by rw [abs_of_pos ht.1];exact ht.2)).1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.the_actual_curvature_singular_set_meets_its_true_central_plane_exactly_at_the_collapsed_topological_core
