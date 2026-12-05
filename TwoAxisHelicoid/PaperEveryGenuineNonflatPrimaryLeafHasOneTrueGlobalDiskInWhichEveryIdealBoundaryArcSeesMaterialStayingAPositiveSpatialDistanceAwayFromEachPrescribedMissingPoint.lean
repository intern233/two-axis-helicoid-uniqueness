import TwoAxisHelicoid.PaperForAnyGlobalHarmonicConformalImmersedUnitDiskTheBoundaryDirectionsWithOneCommonFullSpatialLimitFormATotallyDisconnectedSet
import TwoAxisHelicoid.PaperEveryActualSingleLeafThroughANonflatHeightHasAGlobalEmbeddedHarmonicConformalUnitDiskParameter
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_true_primary_leaf_at_nonflat_height_has_a_single_global_conformal_disk_whose_every_ideal_arc_contains_material_persistently_spatially_separated_from_any_prescribed_point
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n y:E3}(central:IsFlatBlowdownPlane D.atlas n 0)(yr:y∈D.L\D.P)(gap:¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n)):
    ∃(j:RiemannUnitDisk≃ₜ(D.atlas.leaf y))(Z:ℂ→E3),(∀v,(j v:E3)=Z (v:ℂ)) ∧
      (∀z∈complexUnitDisk,HarmonicAt Z z ∧ (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧
        ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)) ∧
      (∀w:E3,∀O:Set ℂ,IsOpen O → (O∩sphere 0 1).Nonempty → ∃ζ∈O∩sphere 0 1,
        ∃ε>0,∃ᶠ z in 𝓝[complexUnitDisk] ζ,ε≤dist (Z z) w) ∧
      ∀w:E3,∀S:Set ℂ,S⊆sphere 0 1 → IsPreconnected S →
        (∀v∈S,Tendsto Z (𝓝[complexUnitDisk] v) (𝓝 w)) → S.Subsingleton:=by
  obtain ⟨j,Z,eq,geom⟩:=every_leaf_through_a_nonflat_height_of_an_arbitrary_original_blowdown_is_an_embedded_harmonic_conformal_unit_disk_in_three_space s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside central yr gap
  refine ⟨j,Z,eq,geom,?_,fun _ _ circ con h=>every_connected_family_of_ideal_unit_disk_directions_with_one_common_full_physical_limit_of_a_regular_conformal_minimal_disk_is_a_singleton geom circ con h⟩
  intro w O op hit
  have bad:=no_nonempty_open_ideal_unit_circle_arc_of_one_regular_conformal_minimal_disk_has_every_full_physical_limit_equal_to_one_spatial_point (w:=w) geom op hit
  push Not at bad
  obtain ⟨ζ,ζo,no⟩:=bad
  refine ⟨ζ,ζo,?_⟩
  rw [Metric.tendsto_nhds] at no
  push Not at no
  obtain ⟨ε,ep,far⟩:=no
  exact ⟨ε,ep,by simpa only [Filter.Frequently,not_le] using far⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_primary_leaf_at_nonflat_height_has_a_single_global_conformal_disk_whose_every_ideal_arc_contains_material_persistently_spatially_separated_from_any_prescribed_point
