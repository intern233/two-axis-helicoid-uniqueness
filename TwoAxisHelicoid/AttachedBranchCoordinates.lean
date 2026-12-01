import TwoAxisHelicoid.HorizontalBranchCoordinates
import TwoAxisHelicoid.PhysicalBranchConnectionAttachment
import TwoAxisHelicoid.PhysicalBridgeInteriorRestriction

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Metric AffineMap
open scoped ComplexConjugate

/-- Rigid normalization preserves the actual access path as well as the
separated bridge. The access region is a subset of the unchanged carrier. -/
theorem physicalBranchConnectionFrom_lineAxisCoordinates {M : Type*}
    [TopologicalSpace M] (Y : M → Fin 3 → ℝ)
    (K U : Set M) (p : M) (r B : ℝ) (u : ℂ) (unit : ‖u‖=1) (c a b : Fin 3 → ℝ) :
    PhysicalBranchConnectionFrom (lineAxisCoordinates u unit c ∘ Y) K r B
      (lineAxisCoordinates u unit c a) (lineAxisCoordinates u unit c b) U p ↔
        PhysicalBranchConnectionFrom Y K r B a b U p := by
  unfold PhysicalBranchConnectionFrom
  simp only [Function.comp_apply,lineAxisCoordinates_physical_distance,
    physicalSegmentTube_lineAxisCoordinates]

/-- Two actual bridge centers are put in the standard placement.
Their paths and separation are preserved; the new slab width is
computed from the original width and the actual center height. -/
theorem physical_branch_standard_coordinates_attached {M : Type*}
    [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {K : Set M}
    {r B δ : ℝ} {c d : Fin 3 → ℝ} {U : Set M} {p : M}
    (positive : 0<B) (height : d 2=c 2)
    (distance : ‖coordinateToEuclidean (d-c)‖=5*B/2)
    (thin : ∀ q∈K, |Y q 2|≤δ) (center : |c 2|≤δ)
    (branches : PhysicalBranchConnectionFrom Y K r B c d U p) :
    ∃ (u : ℂ) (unit : ‖u‖=1),
      (∀ q∈K, |(lineAxisCoordinates u unit c ∘ Y) q 2|≤2*δ) ∧
      PhysicalBranchConnectionFrom (lineAxisCoordinates u unit c ∘ Y) K r B
        0 (horizontalBridgeCenter B) U p := by
  obtain ⟨u,unit,first,second,vertical,_⟩ :=
    horizontal_bridge_standard_coordinates positive height distance
  refine ⟨u,unit,?_,?_⟩
  · intro q hq
    change |lineAxisCoordinates u unit c (Y q) 2|≤2*δ
    rw [vertical]
    have triangle := abs_sub (Y q 2) (c 2)
    linarith [thin q hq]
  · have moved := (physicalBranchConnectionFrom_lineAxisCoordinates Y K U p r B u unit c c d).mpr branches
    simpa only [first,second] using moved

theorem physical_standard_bridge_interior_attached {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {K U : Set M} {p : M} {r B : ℝ}
    (positive : 0<r) (gap : 16*r<B)
    (edge : ∀ q∈frontier K, 4*B≤‖coordinateToEuclidean (Y q)‖)
    (branches : PhysicalBranchConnectionFrom Y K r B 0 (horizontalBridgeCenter B) U p) :
    PhysicalBranchConnectionFrom Y (interior K) r B 0 (horizontalBridgeCenter B) U p := by
  have inside {q : M} (member : q∈K) (near : ‖coordinateToEuclidean (Y q)‖<4*B) :
      q∈interior K := by
    by_contra outside
    exact near.not_ge (edge q ⟨subset_closure member,outside⟩)
  obtain ⟨a,b,aK,bK,aNear,bNear,separate,bridge,access⟩ := branches
  have aNorm : ‖coordinateToEuclidean (Y a)‖<r := by simpa only [sub_zero] using aNear
  have bNorm : ‖coordinateToEuclidean (Y b)‖<r := by simpa only [sub_zero] using bNear
  refine ⟨a,b,inside aK (aNorm.trans (by linarith)),
    inside bK (bNorm.trans (by linarith)),aNear,bNear,separate,?_,access⟩
  exact bridge.mono (fun q hq =>
    ⟨inside hq.1 (standard_bridge_region_norm_lt positive gap hq.2),hq.2⟩)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_branch_standard_coordinates_attached
#print axioms TwoAxisHelicoid.physical_standard_bridge_interior_attached
