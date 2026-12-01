import TwoAxisHelicoid.CompactPatchHorizontalPath
import TwoAxisHelicoid.HorizontalProjectionNormBounds

namespace TwoAxisHelicoid
open Complex Set Metric Topology AffineMap
open scoped Topology RealInnerProductSpace

/-- The second center in the two-branch construction is placed
beyond the tangent point. Both actual branches can be continued
along the connecting segment, through a physical tube of radius 4r. -/
theorem catenoid_branch_transport {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {p : M} (pK : p∈K) {c : Fin 3 → ℝ} {r B : ℝ}
    (positive : 0<r) (gap : 16*r<B)
    (thin : ∀ q∈K, |Y q 2|≤r/200)
    (near : ‖coordinateToEuclidean (Y p)‖≤2*B)
    (height : c 2=Y p 2) (distance : ‖coordinateToEuclidean (Y p-c)‖=B)
    (edge : ∀ q∈frontier K, 8*B<‖coordinateToEuclidean (Y q)‖) :
    ∃ d : Fin 3 → ℝ, d 2=c 2 ∧
      ‖coordinateToEuclidean (d-c)‖=5*B/2 ∧
      ‖coordinateToEuclidean c‖≤3*B ∧ ‖coordinateToEuclidean d‖≤6*B ∧
      ∀ x∈K, ‖coordinateToEuclidean (Y x-c)‖<r →
        ∃ y∈K, ‖coordinateToEuclidean (Y y-d)‖<r ∧
          JoinedIn {q | q∈K ∧ ∃ t∈Icc (0:ℝ) 1,
            dist (coordinateToEuclidean (Y q))
              (lineMap (coordinateToEuclidean c) (coordinateToEuclidean d) t)<4*r} x y := by
  let d := c+(5/2:ℝ) • (Y p-c)
  have bp : 0<B := by linarith
  have sameHeight : d 2=c 2 := by
    change c 2+(5/2:ℝ)*(Y p 2-c 2)=c 2
    rw [height,sub_self,mul_zero,add_zero]
  have centerBound : ‖coordinateToEuclidean c‖≤3*B := by
    have triangle := norm_sub_le (coordinateToEuclidean (Y p))
      (coordinateToEuclidean (Y p-c))
    rw [←map_sub,sub_sub_cancel,distance] at triangle
    linarith
  have secondDistance : ‖coordinateToEuclidean (d-c)‖=5*B/2 := by
    rw [show d-c=(5/2:ℝ) • (Y p-c) by dsimp [d]; abel,map_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<5/2),distance]
    ring
  have secondBound : ‖coordinateToEuclidean d‖≤6*B := by
    have triangle := norm_add_le (coordinateToEuclidean (d-c)) (coordinateToEuclidean c)
    rw [←map_add,sub_add_cancel,secondDistance] at triangle
    linarith
  refine ⟨d,sameHeight,secondDistance,centerBound,secondBound,?_⟩
  intro x xK close
  let V := coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ)
  have equalHeight : ⟪V,coordinateToEuclidean d⟫=⟪V,coordinateToEuclidean c⟫ := by
    rw [real_inner_comm,cartesian_vertical_physical_inner]
    rw [real_inner_comm,cartesian_vertical_physical_inner]
    exact sameHeight
  have boundary : ∀ q∈frontier K, 6*B+4*r≤‖coordinateToEuclidean (Y q)‖ := by
    intro q hq
    have h := edge q hq
    linarith
  have slab : ∀ q∈K, |⟪V,coordinateToEuclidean (Y q)-coordinateToEuclidean c⟫|≤(4*r)/100 := by
    intro q hq
    rw [←map_sub,real_inner_comm,cartesian_vertical_physical_inner]
    change |Y q 2-c 2|≤(4*r)/100
    rw [height]
    have h := abs_sub (Y q 2) (Y p 2)
    have first := thin q hq
    have second := thin p pK
    linarith
  have initial : dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean c)<(4*r)/4 := by
    rw [dist_eq_norm,←map_sub]
    linarith
  obtain ⟨y,yK,small,path⟩ := compact_patch_horizontal_path continuousY regular minimal compactK
    (by positivity : 0<4*r) cartesian_vertical_physical_unit
    (L:=6*B) (by linarith) secondBound equalHeight boundary slab xK initial
  refine ⟨y,yK,?_,path⟩
  rw [dist_eq_norm,←map_sub] at small
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoid_branch_transport
