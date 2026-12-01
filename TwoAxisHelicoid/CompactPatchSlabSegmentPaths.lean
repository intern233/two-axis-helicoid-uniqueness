import TwoAxisHelicoid.CompactPatchSlabPaths
import Mathlib.Analysis.Normed.Affine.AddTorsor

namespace TwoAxisHelicoid
open Complex Set Metric Topology AffineMap
open scoped Topology RealInnerProductSpace

/-- The ball chain needed for following a spatial segment is
constructed with sufficiently fine equal steps. Its lift is an actual
path on the compact minimal patch, contained in the prescribed tube. -/
theorem compact_patch_slab_path_along_segment {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {V a b : SurfaceEuclideanSpace} {r : ℝ} (positive : 0<r) (unit : ‖V‖=1)
    (edge : ∀ t∈Icc (0:ℝ) 1, ∀ q∈frontier K,
      r≤dist (coordinateToEuclidean (Y q)) (lineMap a b t))
    (slab : ∀ t∈Icc (0:ℝ) 1, ∀ q∈K,
      |⟪V,coordinateToEuclidean (Y q)-lineMap a b t⟫|≤r/100)
    {p : M} (pK : p∈K) (near : dist (coordinateToEuclidean (Y p)) a<r/4) :
    ∃ q∈K, dist (coordinateToEuclidean (Y q)) b<r/4 ∧
      JoinedIn {q | q∈K ∧ ∃ t∈Icc (0:ℝ) 1,
        dist (coordinateToEuclidean (Y q)) (lineMap a b t)<r} p q := by
  obtain ⟨N,large⟩ := exists_nat_gt (max (0:ℝ) (2*dist a b/r))
  have np : (0:ℝ)<N := (le_max_left _ _).trans_lt large
  have scale : dist a b/(N:ℝ)<r/2 := by
    apply (div_lt_iff₀ np).mpr
    have h := (div_lt_iff₀ positive).mp ((le_max_right _ _).trans_lt large)
    nlinarith
  let c := fun i : ℕ => lineMap a b ((i:ℝ)/N)
  have parameter {i : ℕ} (hi : i≤N) : (i:ℝ)/N∈Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (Nat.cast_nonneg _) np.le,
      (div_le_one np).mpr (by exact_mod_cast hi)⟩
  have step : ∀ i<N, dist (c i) (c (i+1))≤r/2 := by
    intro i _
    change dist (lineMap a b ((i:ℝ)/N)) (lineMap a b (((i+1:ℕ):ℝ)/N))≤r/2
    rw [dist_lineMap_lineMap,Real.dist_eq]
    have width : (i:ℝ)/N-((i+1:ℕ):ℝ)/N= -(1/(N:ℝ)) := by push_cast; ring
    rw [width,abs_neg,abs_of_pos (div_pos zero_lt_one np)]
    rw [show (1/(N:ℝ))*dist a b=dist a b/N by ring]
    exact scale.le
  have start : c 0=a := by simp [c]
  have finish : c N=b := by simp [c,np.ne']
  obtain ⟨q,qK,close,joined⟩ := compact_patch_slab_path_along_chain
    continuousY regular minimal compactK positive unit c step
    (fun i hi => edge _ (parameter hi)) (fun i hi => slab _ (parameter hi))
    pK (by simpa only [start] using near)
  refine ⟨q,qK,by simpa only [finish] using close,joined.mono ?_⟩
  rintro s ⟨sK,i,hi,small⟩
  exact ⟨sK,(i:ℝ)/N,parameter hi,small⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_patch_slab_path_along_segment
