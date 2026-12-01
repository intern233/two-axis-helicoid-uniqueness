import TwoAxisHelicoid.PhysicalTubeBranchExchange

namespace TwoAxisHelicoid
open Set Metric Topology AffineMap

theorem physical_tube_norm_bound {M : Type*} {Y : M → Fin 3 → ℝ}
    {c d : Fin 3 → ℝ} {R r : ℝ}
    (first : ‖coordinateToEuclidean c‖≤R) (second : ‖coordinateToEuclidean d‖≤R)
    {q : M} (inside : q∈physicalSegmentTube Y c d r) :
    ‖coordinateToEuclidean (Y q)‖<R+r := by
  obtain ⟨t,ht,close⟩ := inside
  let v := lineMap (coordinateToEuclidean c) (coordinateToEuclidean d) t
  have bound : ‖v‖≤R := by
    dsimp only [v]
    rw [lineMap_apply_module]
    have triangle := norm_add_le ((1-t) • coordinateToEuclidean c)
      (t • coordinateToEuclidean d)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1] at triangle
    have firstProduct := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr first)
    have secondProduct := mul_nonneg ht.1 (sub_nonneg.mpr second)
    nlinarith
  have triangle := norm_add_le (coordinateToEuclidean (Y q)-v) v
  rw [sub_add_cancel,←dist_eq_norm] at triangle
  change dist (coordinateToEuclidean (Y q)) v<r at close
  linarith

/-- The bridge produced at the two centers cannot touch the compact
patch boundary: its points lie within radius 8B, while that boundary
is outside that radius. Thus the actual connection lies in the
interior, where the proved plane parameter is available. -/
theorem physical_branch_connection_interior {M : Type*}
    [TopologicalSpace M] [T2Space M] {Y : M → Fin 3 → ℝ}
    {K : Set M} (_compactK : IsCompact K) {r B : ℝ}
    (positive : 0<r) (gap : 16*r<B) {c d : Fin 3 → ℝ}
    (first : ‖coordinateToEuclidean c‖≤6*B)
    (second : ‖coordinateToEuclidean d‖≤6*B)
    (edge : ∀ q∈frontier K, 8*B<‖coordinateToEuclidean (Y q)‖)
    (branches : PhysicalBranchConnection Y K r B c d) :
    PhysicalBranchConnection Y (interior K) r B c d := by
  have bp : 0<B := by linarith
  have confined : ∀ q∈K, q∈physicalSegmentTube Y c d (4*r) ∨
      ‖coordinateToEuclidean (Y q-d)‖<5*B/4 → q∈interior K := by
    intro q qK region
    have small : ‖coordinateToEuclidean (Y q)‖<8*B := by
      rcases region with tube | ball
      · have bound := physical_tube_norm_bound first second tube
        linarith
      · have triangle := norm_add_le (coordinateToEuclidean (Y q-d)) (coordinateToEuclidean d)
        rw [←map_add,sub_add_cancel] at triangle
        linarith
    by_contra notInside
    have boundary : q∈frontier K := ⟨subset_closure qK,notInside⟩
    exact small.not_ge (edge q boundary).le
  obtain ⟨x,y,xK,yK,xNear,yNear,separate,joining⟩ := branches
  have xInside := confined x xK joining.source_mem.2
  have yInside := confined y yK joining.target_mem.2
  refine ⟨x,y,xInside,yInside,xNear,yNear,separate,joining.mono ?_⟩
  intro q hq
  exact ⟨confined q hq.1 hq.2,hq.2⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_branch_connection_interior
