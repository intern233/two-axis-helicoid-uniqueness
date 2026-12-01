import TwoAxisHelicoid.ThinBridgeSphereExclusion
import TwoAxisHelicoid.JordanMinimalPatchMaximum
import TwoAxisHelicoid.PhysicalTubeBranchExchange

namespace TwoAxisHelicoid
open Complex Set Metric Topology AffineMap

/-- The actual spatial segment tube lies in the corresponding
transverse coordinate strip. This is proved using contraction of a
Euclidean coordinate, with no slope or graph assumption. -/
theorem horizontal_bridge_tube_transverse_bound {M : Type*}
    {Y : M → Fin 3 → ℝ} {q : M} {B r : ℝ}
    (inside : q∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) r) :
    |Y q 1|<r := by
  obtain ⟨t,_,close⟩ := inside
  have coordinate := PiLp.dist_apply_le (coordinateToEuclidean (Y q))
    (lineMap (coordinateToEuclidean (0 : Fin 3 → ℝ))
      (coordinateToEuclidean (horizontalBridgeCenter B)) t) (1 : Fin 3)
  have bound := coordinate.trans_lt close
  simpa [Real.dist_eq,lineMap_apply_module,coordinateToEuclidean_apply,horizontalBridgeCenter] using bound

/-- The bounded Jordan filling is constructed on the actual
surface and inherits the bridge-boundary exclusion. In particular
the prohibited two-sphere crossing cannot occur anywhere in this
filling. This does not assume that such a crossing has been produced
by the separate level-set/topological argument. -/
theorem minimal_jordan_bridge_spheres_disjoint {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    {C : Set Schoenflies.Plane} (curve : Schoenflies.IsJordanCurve C)
    {r B : ℝ} (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ z∈closure (Schoenflies.inside C), |Y (χ z) 2|≤r/200)
    (edge : ∀ z∈C, Y (χ z) 0≤4*r ∨
      χ z∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) (4*r) ∨
      ‖coordinateToEuclidean (Y (χ z)-horizontalBridgeCenter B)‖≤5*B/4) :
    ∀ z∈closure (Schoenflies.inside C),
      ¬(‖coordinateToEuclidean (Y (χ z))‖=B ∧
        ‖coordinateToEuclidean (Y (χ z)-horizontalBridgeCenter B)‖=2*B) := by
  obtain ⟨compact,_,boundary⟩ := jordan_filling_compact_boundary curve
  let K := χ '' closure (Schoenflies.inside C)
  have compactK : IsCompact K := compact.image parameter.continuous
  have slabK : ∀ q∈K, |Y q 2|≤r/200 := by
    rintro q ⟨z,hz,rfl⟩
    exact thin z hz
  have edgeK : ∀ q∈frontier K, Y q 0≤4*r ∨ |Y q 1|≤4*r ∨
      ‖coordinateToEuclidean (Y q-horizontalBridgeCenter B)‖≤5*B/4 := by
    intro q hq
    change q∈frontier (χ '' closure (Schoenflies.inside C)) at hq
    rw [open_embedding_frontier_compact_image parameter compact] at hq
    obtain ⟨z,hz,rfl⟩ := hq
    rcases edge z (boundary hz) with left | tube | ball
    · exact Or.inl left
    · exact Or.inr (Or.inl (horizontal_bridge_tube_transverse_bound tube).le)
    · exact Or.inr (Or.inr ball)
  have bound := compact_minimal_thin_bridge_spheres_disjoint continuousY regular minimal
    compactK positive gap slabK edgeK
  intro z hz
  exact bound (χ z) ⟨z,hz,rfl⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_jordan_bridge_spheres_disjoint
