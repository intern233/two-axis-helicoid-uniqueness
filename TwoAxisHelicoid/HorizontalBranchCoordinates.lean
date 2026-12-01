import TwoAxisHelicoid.HorizontalFrameRegularMinimal
import TwoAxisHelicoid.PhysicalTubeBranchExchange

namespace TwoAxisHelicoid
open Complex Set Metric AffineMap
open scoped ComplexConjugate

/-- The bridge's actual rigid coordinates commute with the affine
segment parametrization, including its translation part. -/
theorem lineAxisCoordinates_lineMap (u : ℂ) (unit : ‖u‖=1)
    (c P Q : Fin 3 → ℝ) (t : ℝ) :
    lineAxisCoordinates u unit c (lineMap P Q t)=
      lineMap (lineAxisCoordinates u unit c P) (lineAxisCoordinates u unit c Q) t := by
  change verticalRotation (conj u) (lineMap P Q t-c)=
    lineMap (verticalRotation (conj u) (P-c)) (verticalRotation (conj u) (Q-c)) t
  simp only [lineMap_apply_module]
  have affine : (1-t) • P+t • Q-c=(1-t) • (P-c)+t • (Q-c) := by
    module
  rw [affine,map_add,map_smul,map_smul]

/-- Segment tubes are carried exactly to segment tubes by the actual
horizontal rigid coordinate change. -/
theorem physicalSegmentTube_lineAxisCoordinates {M : Type*}
    (Y : M → Fin 3 → ℝ) (u : ℂ) (unit : ‖u‖=1)
    (c a b : Fin 3 → ℝ) (r : ℝ) :
    physicalSegmentTube (lineAxisCoordinates u unit c ∘ Y)
      (lineAxisCoordinates u unit c a) (lineAxisCoordinates u unit c b) r=
        physicalSegmentTube Y a b r := by
  have distance (q : M) (t : ℝ) :
      dist (coordinateToEuclidean (lineAxisCoordinates u unit c (Y q)))
        (lineMap (coordinateToEuclidean (lineAxisCoordinates u unit c a))
          (coordinateToEuclidean (lineAxisCoordinates u unit c b)) t)=
      dist (coordinateToEuclidean (Y q))
        (lineMap (coordinateToEuclidean a) (coordinateToEuclidean b) t) := by
    have linear (P Q : Fin 3 → ℝ) :
        lineMap (coordinateToEuclidean P) (coordinateToEuclidean Q) t=
          coordinateToEuclidean (lineMap P Q t) := by
      simp only [lineMap_apply_module,map_add,map_smul]
    rw [linear,←lineAxisCoordinates_lineMap,linear,dist_eq_norm,dist_eq_norm]
    simp only [← map_sub coordinateToEuclidean]
    exact lineAxisCoordinates_physical_distance u unit c (Y q) (lineMap a b t)
  ext q
  change (∃ t∈Icc (0:ℝ) 1, _<r) ↔ (∃ t∈Icc (0:ℝ) 1, _<r)
  simp only [Function.comp_apply,distance]

/-- A branch connection retains its full-carrier component separation
and its actual connecting path under the constructed coordinates. -/
theorem physicalBranchConnection_lineAxisCoordinates {M : Type*}
    [TopologicalSpace M] (Y : M → Fin 3 → ℝ)
    (K : Set M) (r B : ℝ) (u : ℂ) (unit : ‖u‖=1) (c a b : Fin 3 → ℝ) :
    PhysicalBranchConnection (lineAxisCoordinates u unit c ∘ Y) K r B
      (lineAxisCoordinates u unit c a) (lineAxisCoordinates u unit c b) ↔
        PhysicalBranchConnection Y K r B a b := by
  unfold PhysicalBranchConnection
  simp only [Function.comp_apply,lineAxisCoordinates_physical_distance,
    physicalSegmentTube_lineAxisCoordinates]

/-- Two actual bridge centers are put in the standard placement.
Their paths and separation are preserved; the new slab width is
computed from the original width and the actual center height. -/
theorem physical_branch_standard_coordinates {M : Type*}
    [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {K : Set M}
    {r B δ : ℝ} {c d : Fin 3 → ℝ}
    (positive : 0<B) (height : d 2=c 2)
    (distance : ‖coordinateToEuclidean (d-c)‖=5*B/2)
    (thin : ∀ q∈K, |Y q 2|≤δ) (center : |c 2|≤δ)
    (branches : PhysicalBranchConnection Y K r B c d) :
    ∃ (u : ℂ) (unit : ‖u‖=1),
      (∀ q∈K, |(lineAxisCoordinates u unit c ∘ Y) q 2|≤2*δ) ∧
      PhysicalBranchConnection (lineAxisCoordinates u unit c ∘ Y) K r B
        0 (horizontalBridgeCenter B) := by
  obtain ⟨u,unit,first,second,vertical,_⟩ :=
    horizontal_bridge_standard_coordinates positive height distance
  refine ⟨u,unit,?_,?_⟩
  · intro q hq
    change |lineAxisCoordinates u unit c (Y q) 2|≤2*δ
    rw [vertical]
    have triangle := abs_sub (Y q 2) (c 2)
    linarith [thin q hq]
  · have moved := (physicalBranchConnection_lineAxisCoordinates Y K r B u unit c c d).mpr branches
    simpa only [first,second] using moved

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_branch_standard_coordinates
