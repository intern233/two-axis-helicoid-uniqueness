import TwoAxisHelicoid.CompactBoundaryMaximum
import TwoAxisHelicoid.RegularMinimalDistanceMaximum
import TwoAxisHelicoid.RegularMinimalCatenoidMaximum

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- Boundary comparison with the actual catenoid foliation for compact
minimal patches. The weak local maximum principle is upgraded using
the independently proved physical distance maximum principle. -/
theorem compact_minimal_patch_catenoid_boundary_bound {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K) {c : Fin 3 → ℝ}
    (inside : ∀ q∈K, Y q-c∈CatenoidThinCone) {B : ℝ}
    (edge : ∀ q∈frontier K, catenoidLeafScale (Y q-c)≤B) :
    ∀ q∈K, catenoidLeafScale (Y q-c)≤B := by
  apply compact_boundary_bound_of_local_constancy compactK
    (g:=fun q => dist (coordinateToEuclidean (Y q)) 0) _
    (((coordinateToEuclidean.continuous.comp continuousY).dist continuous_const).continuousOn)
    _ _ edge
  · intro q qK
    have shifted : ContinuousAt (fun x : M => Y x-c) q :=
      continuousY.continuousAt.sub continuousAt_const
    exact ((catenoidLeafScale_analytic (inside q qK)).continuousAt.comp (f := fun x : M => Y x-c)
      shifted).continuousWithinAt
  · intro p pK maximum
    exact minimal_manifold_catenoid_parameter_extremum regular minimal
      (inside p (interior_subset pK)) (Or.inr maximum)
  · intro p _
    exact minimal_manifold_no_local_distance_max regular minimal p 0

/-- The entire compact minimal patch remains between the catenoid
leaves bounding its actual topological boundary. -/
theorem compact_minimal_patch_catenoid_boundary_interval {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K) {c : Fin 3 → ℝ}
    (inside : ∀ q∈K, Y q-c∈CatenoidThinCone) {A B : ℝ}
    (edge : ∀ q∈frontier K, catenoidLeafScale (Y q-c)∈Icc A B) :
    ∀ q∈K, catenoidLeafScale (Y q-c)∈Icc A B := by
  have upper := compact_minimal_patch_catenoid_boundary_bound continuousY regular minimal compactK
    inside (fun q hq => (edge q hq).2)
  have lower : ∀ q∈K, -catenoidLeafScale (Y q-c)≤-A := by
    apply compact_boundary_bound_of_local_constancy compactK
      (g:=fun q => dist (coordinateToEuclidean (Y q)) 0) _
      (((coordinateToEuclidean.continuous.comp continuousY).dist continuous_const).continuousOn)
      _ _ (fun q hq => neg_le_neg (edge q hq).1)
    · intro q qK
      have shifted : ContinuousAt (fun x : M => Y x-c) q :=
        continuousY.continuousAt.sub continuousAt_const
      exact ((catenoidLeafScale_analytic (inside q qK)).continuousAt.comp (f := fun x : M => Y x-c)
        shifted).neg.continuousWithinAt
    · intro p pK maximum
      have minimum : IsLocalMin (fun q => catenoidLeafScale (Y q-c)) p := by
        filter_upwards [maximum] with q hq
        exact neg_le_neg_iff.mp hq
      filter_upwards [minimal_manifold_catenoid_parameter_extremum regular minimal
        (inside p (interior_subset pK)) (Or.inl minimum)] with q equal
      exact congrArg Neg.neg equal
    · intro p _
      exact minimal_manifold_no_local_distance_max regular minimal p 0
  intro q qK
  exact ⟨neg_le_neg_iff.mp (lower q qK),upper q qK⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_minimal_patch_catenoid_boundary_interval
