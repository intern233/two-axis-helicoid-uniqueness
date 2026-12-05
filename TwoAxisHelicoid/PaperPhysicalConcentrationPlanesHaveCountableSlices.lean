import TwoAxisHelicoid.PaperUnboundedPhysicalSheetsThroughEveryNonzeroSingularity
import TwoAxisHelicoid.PaperRawPlanarConcentrationWithoutSingularResidual
import TwoAxisHelicoid.PaperRegularPointsDenseInEveryPhysicalPlane
import TwoAxisHelicoid.PaperDoublePlaneSingularSliceCountable

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- All the actual area-concentration planes share the double-leaf normal;
each such height has only countably many singular points, including on
planes with arbitrary configurations of other leaves. -/
theorem raw_concentration_planes_with_countable_slices_and_common_double_normal
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 

    {N:s.carrier→E3} (nc:Continuous N) (uN:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (sphereMass : ∀ r : ℝ, 0 < r → ∃ y ∈ areaConcentrationSet (s.rescaledPhysicalArea a) (l : Filter ℕ), ‖y‖ = r) :
    ∃ (n : E3) (J : Set ℝ), ‖n‖ = 1 ∧ IsClosed J ∧ 0 ∈ J ∧
      areaConcentrationSet (s.rescaledPhysicalArea a) (l : Filter ℕ) = {y : E3 | inner ℝ n y ∈ J} ∧
      (∀ t ∈ J, (S ∩ {y : E3 | inner ℝ n y = t}).Countable) ∧
      (∀ y ∈ L \ S, HasDoubleNormalSheets s N a l S L y →
        A.leaf y = {z : E3 | inner ℝ n z = inner ℝ n y} \ S) ∧
      (∀ y : E3, inner ℝ n y ∈ J → y ∉ S →
        A.leaf y = {z : E3 | inner ℝ n z = inner ℝ n y} \ S) := by
  let C := areaConcentrationSet (s.rescaledPhysicalArea a) (l : Filter ℕ)
  have closed : IsClosed C := areaConcentrationSet_closed _ _
  have maximum := fun (y:E3) (yc:y∈C) (nz:y≠0) =>
    actual_total_area_concentration_two_plane_maximum_principle s A.positive (shrinks.mono_left finer) yc nz
  obtain ⟨p,pc,pnorm⟩ := sphereMass 1 zero_lt_one
  have pn : p ≠ 0 := by rintro rfl; simp at pnorm
  have den := raw_two_plane_maximum_principle_implies_regular_points_dense_off_origin s a shrinks finer A blowup regular hits outside C closed maximum p pc pn
  obtain ⟨v,⟨vc,ns⟩,_⟩ := Metric.mem_closure_iff.mp den 1 zero_lt_one
  have reg {y:E3} (yc:y∈C) (ys:y∉S) : y∈L \ S := ⟨actual_concentration_point_mem_limit finer outside yc,ys⟩
  have dbl {y:E3} (yc:y∈C) (ys:y∉S) := A.concentration_regular_implies_double_sheets nc uN orth finer regular hits (reg yc ys) yc
  obtain ⟨n,unit,all⟩ := raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set nc uN orth a shrinks finer A blowup regular hits outside v (reg vc ns)
    (⟨v,A.mem_leaf_self v⟩:IntrinsicBlowdownLeaf A v) (dbl vc ns)
  have geom {y:E3} (yr:y∈L \ S) (dy:HasDoubleNormalSheets s N a l S L y) :=
    all y yr (⟨y,A.mem_leaf_self y⟩ : IntrinsicBlowdownLeaf A y) dy
  have saturated (y:E3) (yc:y∈C) (ys:y∉S) : A.leaf y ⊆ C := by
    have iffY := A.concentration_iff_unbounded_normal_fiber nc uN orth finer regular hits outside (reg yc ys)
    have along := A.unbounded_normal_fiber_everywhere_on_actual_leaf nc uN orth finer regular hits outside (reg yc ys) (iffY.mp yc)
    intro z zh
    exact (A.concentration_iff_unbounded_normal_fiber nc uN orth finer regular hits outside (A.leaf_subset_regular (reg yc ys) zh)).mpr (along z zh)
  obtain ⟨J,jc,_,decomp⟩ := closed_support_with_planar_regular_points closed n unit (by
    intro y yc ys z ht
    apply closure_minimal (saturated y yc ys) closed
    rw [(geom (reg yc ys) (dbl yc ys)).2.1]
    exact ht)
  obtain ⟨eq,zj,_⟩ := raw_planar_concentration_has_no_singular_residual s a shrinks finer A blowup regular hits outside closed jc decomp sphereMass maximum
  have dim := (raw_blowdown_singular_projection_cover s a shrinks finer A blowup regular hits outside).1
  refine ⟨n,J,unit,jc,zj,eq,?_,fun y yr dy => (geom yr dy).1,?_⟩
  · intro t tj
    obtain ⟨y,yt,ys⟩ := physical_affine_plane_has_point_off_one_dimensional_set dim unit t
    have yc : y∈C := (Set.ext_iff.mp eq y).mpr (show inner ℝ n y∈J from yt.symm ▸ tj)
    have g := geom (reg yc ys) (dbl yc ys)
    let P : FilledLeafAffinePlane A y := ⟨n,unit,fun w => by
      have h := A.filled_leaf_position_mem_regular_closure w
      rw [g.2.1] at h
      exact h,fun z nz ht => g.2.2 z ht nz⟩
    have cnt := P.countable_singular_slice finer regular (reg yc ys)
    change (S ∩ {z:E3 | inner ℝ n z = inner ℝ n y}).Countable at cnt
    rwa [yt] at cnt
  · intro y hy ys
    have yc : y∈C := (Set.ext_iff.mp eq y).mpr hy
    exact (geom (reg yc ys) (dbl yc ys)).1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_concentration_planes_with_countable_slices_and_common_double_normal
