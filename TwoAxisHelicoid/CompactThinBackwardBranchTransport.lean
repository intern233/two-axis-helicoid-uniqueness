import TwoAxisHelicoid.CompactBranchPathSeparation
import TwoAxisHelicoid.BackwardTubeGeometry
import TwoAxisHelicoid.CompactPatchHorizontalPath
import TwoAxisHelicoid.HorizontalProjectionNormBounds

namespace TwoAxisHelicoid
open Complex Set Metric Topology AffineMap
open scoped Topology RealInnerProductSpace

/-- Two endpoints that cannot be joined in the backward part of an
actual compact minimal patch extend along the same horizontal
segment. At a backward center with a full ball margin, the new
endpoints belong to distinct physical ball components in the whole
surface. All extension paths are constructed by the slab barrier. -/
theorem compact_thin_backward_branch_transport {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compactK : IsCompact K)
    {z : Fin 3 → ℝ} {r R L : ℝ} (positive : 0<r) (room : r<R)
    (backward : z 0≤0) (horizontal : z 2=0) (targetBound : ‖coordinateToEuclidean z‖≤L)
    (margin : z 0+R≤4*r)
    (edge : ∀ q∈frontier K, L+max (4*r) R≤‖coordinateToEuclidean (Y q)‖)
    (thin : ∀ q∈K, |Y q 2|≤r/200)
    {a b : M} (aK : a∈K) (bK : b∈K)
    (aNear : ‖coordinateToEuclidean (Y a)‖<r) (bNear : ‖coordinateToEuclidean (Y b)‖<r)
    (separate : ¬JoinedIn {q | q∈interior K ∧ Y q 0<4*r} a b) :
    ∃ x y : M, x∈interior K ∧ y∈interior K ∧
      ‖coordinateToEuclidean (Y x-z)‖<r ∧ ‖coordinateToEuclidean (Y y-z)‖<r ∧
      connectedComponentIn {q | ‖coordinateToEuclidean (Y q-z)‖<R} x≠
        connectedComponentIn {q | ‖coordinateToEuclidean (Y q-z)‖<R} y ∧
      JoinedIn (interior K∩physicalSegmentTube Y 0 z (4*r)) a x ∧
      JoinedIn (interior K∩physicalSegmentTube Y 0 z (4*r)) b y := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace ℂ M
  let V := coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ)
  have nonnegative : 0≤L := (norm_nonneg _).trans targetBound
  have zeroBound : ‖coordinateToEuclidean (0 : Fin 3 → ℝ)‖≤L := by
    simpa only [map_zero,norm_zero] using nonnegative
  have height : ⟪V,coordinateToEuclidean z⟫=⟪V,coordinateToEuclidean (0 : Fin 3 → ℝ)⟫ := by
    rw [real_inner_comm,cartesian_vertical_physical_inner,map_zero,inner_zero_right,horizontal]
  have boundary : ∀ q∈frontier K, L+4*r≤‖coordinateToEuclidean (Y q)‖ := by
    intro q hq
    exact (add_le_add (le_refl L) (le_max_left (4*r) R)).trans (edge q hq)
  have slab : ∀ q∈K,
      |⟪V,coordinateToEuclidean (Y q)-coordinateToEuclidean (0 : Fin 3 → ℝ)⟫|≤(4*r)/100 := by
    intro q hq
    rw [map_zero,sub_zero,real_inner_comm,cartesian_vertical_physical_inner]
    have bound := thin q hq
    linarith
  have tubeInterior : K∩physicalSegmentTube Y 0 z (4*r)⊆interior K := by
    intro q hq
    have small := physical_tube_norm_bound zeroBound targetBound hq.2
    by_contra outside
    exact small.not_ge (boundary q ⟨subset_closure hq.1,outside⟩)
  have extend (p : M) (pK : p∈K) (near : ‖coordinateToEuclidean (Y p)‖<r) :
      ∃ q∈interior K, ‖coordinateToEuclidean (Y q-z)‖<r ∧
        JoinedIn (interior K∩physicalSegmentTube Y 0 z (4*r)) p q := by
    have initial : dist (coordinateToEuclidean (Y p))
        (coordinateToEuclidean (0 : Fin 3 → ℝ))<(4*r)/4 := by
      rw [map_zero,dist_zero_right]
      linarith
    obtain ⟨q,qK,close,path⟩ := compact_patch_horizontal_path continuousY regular minimal
      compactK (by positivity : 0<4*r) cartesian_vertical_physical_unit zeroBound targetBound
      height boundary slab pK initial
    have tubePath : JoinedIn (K∩physicalSegmentTube Y 0 z (4*r)) p q := path
    have insidePath : JoinedIn (interior K∩physicalSegmentTube Y 0 z (4*r)) p q :=
      tubePath.mono (fun s hs => ⟨tubeInterior hs,hs.2⟩)
    refine ⟨q,insidePath.target_mem.1,?_,insidePath⟩
    rw [dist_eq_norm,←map_sub] at close
    linarith
  obtain ⟨x,xK,xNear,first⟩ := extend a aK aNear
  obtain ⟨y,yK,yNear,second⟩ := extend b bK bNear
  let S := {q : M | ‖coordinateToEuclidean (Y q-z)‖<R}
  let U := {q : M | q∈interior K ∧ Y q 0<4*r}
  have openS : IsOpen S := isOpen_lt
    ((coordinateToEuclidean.continuous.comp (continuousY.sub continuous_const)).norm) continuous_const
  have avoids : Disjoint S (frontier K) := by
    apply Set.disjoint_left.mpr
    intro q hq hfrontier
    have triangle := norm_add_le (coordinateToEuclidean (Y q-z)) (coordinateToEuclidean z)
    rw [←map_add,sub_add_cancel] at triangle
    have lower := edge q hfrontier
    have roomR := le_max_right (4*r) R
    change ‖coordinateToEuclidean (Y q-z)‖<R at hq
    linarith
  have ballContained : interior K∩S⊆U := fun q hq =>
    ⟨hq.1,backward_ball_coordinate_bound margin hq.2⟩
  have tubeContained : interior K∩physicalSegmentTube Y 0 z (4*r)⊆U := fun q hq =>
    ⟨hq.1,backward_segment_tube_coordinate_bound backward hq.2⟩
  have distinct := compact_patch_components_separated_after_paths compactK openS avoids ballContained
    separate (first.mono tubeContained) (second.mono tubeContained)
    (interior_subset xK) (xNear.trans room) (yNear.trans room)
  exact ⟨x,y,xK,yK,xNear,yNear,distinct,first,second⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_thin_backward_branch_transport
