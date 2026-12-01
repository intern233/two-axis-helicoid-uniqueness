import TwoAxisHelicoid.StandardBackwardBranchExtension

namespace TwoAxisHelicoid
open Complex Set Topology AffineMap

theorem horizontalBridgeCenter_norm {B : ℝ} (nonnegative : 0≤B) :
    ‖coordinateToEuclidean (horizontalBridgeCenter B)‖=5*B/2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0≤5*B/2)).mp
  have squared : ‖coordinateToEuclidean (horizontalBridgeCenter B)‖^2=(5*B/2)^2 := by
    simpa [horizontalBridgeCenter] using bridge_cartesian_norm_sq (horizontalBridgeCenter B)
  exact squared

/-- The whole forward bridge region lies strictly inside the comparison
ball of radius `4B`, including the complete connecting tube. -/
theorem standard_bridge_region_norm_lt {M : Type*} {Y : M → Fin 3 → ℝ}
    {r B : ℝ} (positive : 0<r) (gap : 16*r<B) {q : M}
    (region : q∈physicalSegmentTube Y 0 (horizontalBridgeCenter B) (4*r) ∨
      ‖coordinateToEuclidean (Y q-horizontalBridgeCenter B)‖<5*B/4) :
    ‖coordinateToEuclidean (Y q)‖<4*B := by
  have bp : 0<B := by linarith
  have center := horizontalBridgeCenter_norm bp.le
  rcases region with tube | ball
  · obtain ⟨t,ht,small⟩ := tube
    let L := lineMap (coordinateToEuclidean (0 : Fin 3 → ℝ))
      (coordinateToEuclidean (horizontalBridgeCenter B)) t
    have lineBound : ‖L‖≤5*B/2 := by
      dsimp only [L]
      simp only [lineMap_apply_module,map_zero,smul_zero,zero_add,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg ht.1,center]
      nlinarith [ht.2]
    have triangle := norm_add_le (coordinateToEuclidean (Y q)-L) L
    rw [sub_add_cancel,←dist_eq_norm] at triangle
    change dist (coordinateToEuclidean (Y q)) L<4*r at small
    linarith
  · have triangle := norm_add_le
      (coordinateToEuclidean (Y q-horizontalBridgeCenter B))
      (coordinateToEuclidean (horizontalBridgeCenter B))
    rw [←map_add,sub_add_cancel,center] at triangle
    linarith

/-- The boundary clearance places every point of the actual bridge in
the disk interior. No confinement of its connecting path is assumed. -/
theorem physical_standard_bridge_interior {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {K : Set M} {r B : ℝ}
    (positive : 0<r) (gap : 16*r<B)
    (edge : ∀ q∈frontier K, 4*B≤‖coordinateToEuclidean (Y q)‖)
    (branches : PhysicalBranchConnection Y K r B 0 (horizontalBridgeCenter B)) :
    PhysicalBranchConnection Y (interior K) r B 0 (horizontalBridgeCenter B) := by
  have inside {q : M} (member : q∈K) (near : ‖coordinateToEuclidean (Y q)‖<4*B) :
      q∈interior K := by
    by_contra outside
    exact near.not_ge (edge q ⟨subset_closure member,outside⟩)
  obtain ⟨a,b,aK,bK,aNear,bNear,separate,bridge⟩ := branches
  have aNorm : ‖coordinateToEuclidean (Y a)‖<r := by simpa only [sub_zero] using aNear
  have bNorm : ‖coordinateToEuclidean (Y b)‖<r := by simpa only [sub_zero] using bNear
  refine ⟨a,b,inside aK (aNorm.trans (by linarith)),
    inside bK (bNorm.trans (by linarith)),aNear,bNear,separate,?_⟩
  exact bridge.mono (fun q hq =>
    ⟨inside hq.1 (standard_bridge_region_norm_lt positive gap hq.2),hq.2⟩)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_standard_bridge_interior
