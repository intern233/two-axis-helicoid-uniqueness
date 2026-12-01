import TwoAxisHelicoid.CompactPatchSlabSegmentPaths

namespace TwoAxisHelicoid
open Complex Set Metric Topology AffineMap
open scoped Topology RealInnerProductSpace

/-- Equal-height endpoints and an actual boundary distance suffice
to construct the surface path along their segment. The slab and
boundary inequalities for all intermediate centers are derived. -/
theorem compact_patch_horizontal_path {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {V a b : SurfaceEuclideanSpace} {r L : ℝ} (positive : 0<r) (unit : ‖V‖=1)
    (boundA : ‖a‖≤L) (boundB : ‖b‖≤L) (height : ⟪V,b⟫=⟪V,a⟫)
    (edge : ∀ q∈frontier K, L+r≤‖coordinateToEuclidean (Y q)‖)
    (slab : ∀ q∈K, |⟪V,coordinateToEuclidean (Y q)-a⟫|≤r/100)
    {p : M} (pK : p∈K) (near : dist (coordinateToEuclidean (Y p)) a<r/4) :
    ∃ q∈K, dist (coordinateToEuclidean (Y q)) b<r/4 ∧
      JoinedIn {q | q∈K ∧ ∃ t∈Icc (0:ℝ) 1,
        dist (coordinateToEuclidean (Y q)) (lineMap a b t)<r} p q := by
  have bounds (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖lineMap a b t‖≤L := by
    rw [lineMap_apply_module]
    calc
      _≤‖(1-t) • a‖+‖t • b‖ := norm_add_le _ _
      _=(1-t)*‖a‖+t*‖b‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      _≤L := by
        have first := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr boundA)
        have second := mul_nonneg ht.1 (sub_nonneg.mpr boundB)
        nlinarith
  have heights (t : ℝ) : ⟪V,lineMap a b t⟫=⟪V,a⟫ := by
    rw [lineMap_apply_module,inner_add_right,inner_smul_right,inner_smul_right,height]
    ring
  apply compact_patch_slab_path_along_segment continuousY regular minimal compactK positive unit
    (pK:=pK) (near:=near)
  · intro t ht q hq
    have triangle := norm_sub_norm_le (coordinateToEuclidean (Y q)) (lineMap a b t)
    rw [←dist_eq_norm] at triangle
    have h := edge q hq
    have bounded := bounds t ht
    linarith
  · intro t _ q hq
    rw [inner_sub_right,heights]
    simpa only [inner_sub_right] using slab q hq

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_patch_horizontal_path
