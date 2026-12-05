import TwoAxisHelicoid.PaperEveryBoundedNonflatLeafOfAnyUnmarkedOriginalBlowdownHasANonzeroGenuineFaceSingularityWhereTheEntireRealLineOfTrueMaterialCompanionDifferencesIsAttained
import TwoAxisHelicoid.PaperParallelRegularBlowdownPlaquesControlAllMaterialNormalLinesOnEveryCompactSubsetOfTheirRegion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- For an isolated core, every supported height in the entire closed
slab between any two actual planes is a genuine complete affine plane.
The original normal lines converge uniformly on each compact subset of
that slab avoiding the origin, including both bounding planes. -/
theorem an_unmarked_blowdown_with_only_its_core_singular_has_only_genuine_flat_planes_between_any_two_parallel_flat_levels_and_uniform_parallel_original_normals_on_every_compact_subslab_away_from_zero
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(central:IsFlatBlowdownPlane A n 0)(core:∀z∈S,z=0)
    {b e:ℝ}(fb:IsFlatBlowdownPlane A n b)(fe:IsFlatBlowdownPlane A n e):
    (∀y∈L,inner ℝ y n∈Icc b e → IsFlatBlowdownPlane A n (inner ℝ y n)) ∧
      ∀(N:E3→E3),IsGeometricUnitNormalField s.image N → ∀K:Set E3,IsCompact K → (0:E3)∉K →
        (∀x∈K,inner ℝ x n∈Icc b e) → ∀ε>0,
          let X:=coordinateToEuclidean ∘ s.position
          ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,a i • X q∈K → ‖N (X q)-n‖<ε ∨ ‖N (X q)+n‖<ε:=by
  have full(y:E3)(yl:y∈L)(inside:inner ℝ y n∈Icc b e):IsFlatBlowdownPlane A n (inner ℝ y n):=by
    by_cases nb:inner ℝ y n=b
    · exact nb ▸ fb
    by_cases ne:inner ℝ y n=e
    · exact ne ▸ fe
    by_cases ys:y∈S
    · simpa only [core y ys,inner_zero_left] using central
    have yr:y∈L \ S:=⟨yl,ys⟩
    by_contra gap
    have low:∀z∈A.leaf y,b< inner ℝ z n:=by
      rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fb yr nb with pos|neg
      · exact pos
      · exact (inside.1.not_gt (neg y (A.mem_leaf_self y))).elim
    have high:∀z∈A.leaf y,inner ℝ z n<e:=by
      rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fe yr ne with pos|neg
      · exact (inside.2.not_gt (pos y (A.mem_leaf_self y))).elim
      · exact neg
    have bounded:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H:=by
      refine ⟨max (-b) e,?_⟩
      intro z zl
      exact abs_le.mpr ⟨by linarith [low z zl,le_max_left (-b) e],(high z zl).le.trans (le_max_right _ _)⟩
    obtain ⟨x,xs,_,nz,_⟩:=a_bounded_nonflat_leaf_of_any_original_blowdown_forces_every_real_coincident_point_companion_difference_at_one_nonzero_face_singularity s finer sh A blow regular hits outside central yr gap bounded
    exact nz (core x xs)
  refine ⟨full,?_⟩
  intro N normal K ck off levels ε ep
  apply uniform_material_normal_lines_over_any_compact_set_of_parallel_regular_blowdown_plaques s normal finer A regular hits outside ck _ ep
  intro z zk zl
  have zr:z∈L \ S:=⟨zl,fun pin=>off ((core z pin) ▸ zk)⟩
  have fc:=full z zl (levels z zk)
  exact ⟨zr,A.given_normal_eq_chart_sign zr central.1 (fc.2.2.2 z zr rfl z (A.mem_leaf_self z))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_unmarked_blowdown_with_only_its_core_singular_has_only_genuine_flat_planes_between_any_two_parallel_flat_levels_and_uniform_parallel_original_normals_on_every_compact_subslab_away_from_zero
