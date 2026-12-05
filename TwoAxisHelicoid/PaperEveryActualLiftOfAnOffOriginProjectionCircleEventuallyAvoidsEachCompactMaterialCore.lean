import TwoAxisHelicoid.PaperExactPhysicalDistancesBetweenTheTwoAxisProjectionAndItsVerticalHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology
/-- Every point of a fixed compact material core eventually projects into
an arbitrarily small disk on the original sequence of shrinking scales. -/
theorem all_scaled_two_axis_projections_of_a_fixed_compact_original_core_shrink_to_zero
    (s : PaperSurface) {K : Set s.carrier} (ck : IsCompact K)
    {α : Type*} {l : Filter α} {a : α → ℝ} (sh : Tendsto a l (𝓝 0)) {d : ℝ} (dp : 0 < d) :
    ∀ᶠ i in l, ∀ p : s.carrier, d ≤ ‖physicalTwoAxisAmbientProjection (a i • coordinateToEuclidean (s.position p))‖ → p ∉ K := by
  let Q := physicalTwoAxisAmbientProjection
  let P := Q ∘ coordinateToEuclidean ∘ s.position
  have pc : Continuous P := Q.continuous.comp (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  by_cases nonempty : K.Nonempty
  · obtain ⟨w,_,bound⟩ := ck.exists_isMaxOn nonempty (continuous_norm.comp pc).continuousOn
    have cv : Tendsto (fun i => ‖a i‖*‖P w‖) l (𝓝 0) := by
      simpa only [norm_zero,zero_mul] using sh.norm.mul_const ‖P w‖
    filter_upwards [cv.eventually (Iio_mem_nhds dp)] with i small
    intro p near hp
    change d ≤ ‖Q (a i • coordinateToEuclidean (s.position p))‖ at near
    rw [map_smul,norm_smul] at near
    exact small.not_ge (near.trans (mul_le_mul_of_nonneg_left (bound hp) (norm_nonneg _)))
  · exact .of_forall fun _ p _ hp => nonempty ⟨p,hp⟩

/-- This escape holds simultaneously for all sheets over the round circle;
no height error estimate or selected lifting parametrization is needed. -/
theorem all_original_material_over_a_projected_circle_missing_the_origin_eventually_avoids_every_compact_core
    (s : PaperSurface) {K : Set s.carrier} (ck : IsCompact K)
    {α : Type*} {l : Filter α} {a : α → ℝ} (sh : Tendsto a l (𝓝 0))
    {c : ℂ} {r : ℝ} (small : r < ‖c‖) :
    ∀ᶠ i in l, ∀ p : s.carrier, ‖physicalTwoAxisAmbientProjection (a i • coordinateToEuclidean (s.position p))-c‖=r → p ∉ K := by
  filter_upwards [all_scaled_two_axis_projections_of_a_fixed_compact_original_core_shrink_to_zero s ck sh (sub_pos.mpr small)] with i away
  intro p circle
  apply away
  have h := norm_sub_norm_le c (physicalTwoAxisAmbientProjection (a i • coordinateToEuclidean (s.position p)))
  rw [norm_sub_rev,circle] at h
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_material_over_a_projected_circle_missing_the_origin_eventually_avoids_every_compact_core
