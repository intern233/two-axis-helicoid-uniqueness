import TwoAxisHelicoid.CompactCatenoidMaximum
import TwoAxisHelicoid.CatenoidRadialBounds
import TwoAxisHelicoid.ClosedLowerCutBoundary

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff

/-- A compact minimal patch in a thin slab obeys the catenoid boundary
bound even if its interior enters the central ball where the foliation
is not defined analytically. That ball is cut out and its new boundary
is controlled by the proved physical radial inequality. -/
theorem compact_slab_catenoid_boundary_bound {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K) {c : Fin 3 → ℝ} {r B : ℝ}
    (positive : 0<r) (radiusBound : r≤B)
    (thin : ∀ q∈K, |(Y q-c) 2|≤r/100)
    (edge : ∀ q∈frontier K, catenoidLeafScale (Y q-c)≤B) :
    ∀ q∈K, catenoidLeafScale (Y q-c)≤B := by
  let d := fun q => ‖coordinateToEuclidean (Y q-c)‖
  let L := K∩d ⁻¹' Ici r
  have continuousD : Continuous d :=
    (coordinateToEuclidean.continuous.comp (continuousY.sub continuous_const)).norm
  have compactL : IsCompact L := compactK.of_isClosed_subset
    (compactK.isClosed.inter (isClosed_Ici.preimage continuousD)) inter_subset_left
  have inside : ∀ q∈L, Y q-c∈CatenoidThinCone := fun q hq =>
    thin_slab_outside_ball_in_catenoid_cone positive (thin q hq.1) hq.2
  have edgeL : ∀ q∈frontier L, catenoidLeafScale (Y q-c)≤B := by
    intro q hq
    obtain ⟨_,_,old|level⟩ := closed_lower_cut_frontier compactK.isClosed continuousD r hq
    · exact edge q old
    · exact (catenoidLeafScale_le_physical_norm _).trans (level.le.trans radiusBound)
  have bound := compact_minimal_patch_catenoid_boundary_bound continuousY regular minimal compactL inside edgeL
  intro q qK
  by_cases outside : r≤d q
  · exact bound q ⟨qK,outside⟩
  · exact (catenoidLeafScale_le_physical_norm _).trans ((le_of_not_ge outside).trans radiusBound)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_slab_catenoid_boundary_bound
