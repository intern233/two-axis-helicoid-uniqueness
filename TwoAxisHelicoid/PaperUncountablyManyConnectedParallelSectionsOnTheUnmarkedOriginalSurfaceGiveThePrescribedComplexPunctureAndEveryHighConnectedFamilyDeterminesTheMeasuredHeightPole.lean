import TwoAxisHelicoid.PaperSparseExactSphereCountsOnUncountablyManyParallelPlanesFillTheSpecifiedOriginalEnd
import TwoAxisHelicoid.PaperEveryHolomorphicOnePointFillingOfTheActualSurfaceSuppliesAGenuineHolomorphicPuncturedDiskChart
import TwoAxisHelicoid.PaperEveryProperRotationCarriesThePrescribedPhysicalUnitNormalAndOriginalFilledCoordinateExactly
import TwoAxisHelicoid.PaperOneHighConnectedSectionAndOneBoundedPhysicalNormalLatitudeGiveAllActualEndWeierstrassPoles

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Uncountably many connected whole physical sections in one fixed direction
force a genuine puncture of the specified complex structure. -/
theorem uncountably_many_connected_whole_parallel_physical_sections_force_a_true_puncture_in_the_given_original_complex_structure
    (s : PaperSurface) {M : Set E3} (hs : s.image = M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M}
    (hS : IsComplexStructureOf M N S) (n : E3) (unit : ‖n‖ = 1)
    (many : ¬ {c : ℝ | IsPreconnected {p : M | inner ℝ (p:E3) n = c}}.Countable) :
    letI := S
    ∃ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M := by
  let _ := S
  apply a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate
    (show IsEmbeddedMinimalPuncturedTorus M from ⟨s,hs⟩) hS
  apply paper_construction_2_9_part_2_of_sparse_whole_plane_component_counts_on_exact_spheres s hs normal hS n unit
  intro count
  apply many (count.mono ?_)
  intro c connected
  let L := {p : M | inner ℝ (p:E3) n = c}
  let _ : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp connected
  refine ⟨1, Filter.Eventually.frequently (Filter.Eventually.of_forall fun R => ?_)⟩
  have sub : connectedComponent '' {p : L | ‖(p.val:E3)‖ = R} ⊆ {univ} := by
    rintro _ ⟨q, _, rfl⟩
    exact Set.Subset.antisymm (subset_univ _) (isPreconnected_univ.subset_connectedComponent (mem_univ q))
  simpa only [encard_singleton, Nat.cast_one] using encard_le_encard sub

/-- A cofinal family of connected complete cross-sections survives the
rotation aligning its physical direction with the height axis. -/
theorem cofinal_uncountable_families_of_connected_original_sections_supply_a_connected_generic_high_level_in_any_frame_aligning_their_normal
    {M : Set E3} {n : E3} (R : E3 ≃ₗᵢ[ℝ] E3) (align : R.symm e3 = n)
    (many : ∀ k : ℝ, ¬ {c : ℝ | k < c ∧ IsPreconnected {p : M | inner ℝ (p:E3) n = c}}.Countable)
    {B : Set ℝ} (small : B.Countable) (t : ℝ) :
    ∃ c : ℝ, t < |c| ∧ c ∉ B ∧ IsPreconnected {p : R '' M | (p:E3) 2 = c} := by
  obtain ⟨c,room,out⟩ := not_subset.mp (fun sub => many t (small.mono sub))
  let j : M ≃ₜ (R '' M) := R.toHomeomorph.image M
  have height (p:M) : ((j p:E3) 2) = inner ℝ (p:E3) n := by
    change (R (p:E3)) 2 = _
    rw [←align,←R.inner_map_map,R.apply_symm_apply,inner_e3]
  have eq : {p:R '' M | (p:E3) 2=c} = j '' {p:M | inner ℝ (p:E3) n=c} := by
    ext p
    constructor
    · intro h
      refine ⟨j.symm p,?_,j.apply_symm_apply _⟩
      change inner ℝ (j.symm p:E3) n = c
      rw [←height,j.apply_symm_apply]
      exact h
    · rintro ⟨q,h,rfl⟩
      exact (height q).trans h
  exact ⟨c,room.1.trans_le (le_abs_self _),out,eq ▸ room.2.image _ j.continuous.continuousOn⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uncountably_many_connected_whole_parallel_physical_sections_force_a_true_puncture_in_the_given_original_complex_structure
#print axioms TwoAxisHelicoid.Paper.cofinal_uncountable_families_of_connected_original_sections_supply_a_connected_generic_high_level_in_any_frame_aligning_their_normal
