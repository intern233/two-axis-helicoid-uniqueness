import TwoAxisHelicoid.PaperEveryActualBlowdownOfAnArbitraryOriginalPuncturedTorusHasANonzeroSingularityOrATrueDoubleSheetOnTheUnitSphere
import TwoAxisHelicoid.PaperOneAffineFlatLevelDeterminesEveryNonzeroSingularAndRegularDoubleLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Every actual blowdown of every original unmarked embedded minimal
punctured torus contains a genuine full affine plane. A regular leaf fills
the plane away from the singularities and its closure is the entire
plane. The only inputs are the original surface and the blowdown data. -/
theorem every_actual_blowdown_of_every_unmarked_original_embedded_minimal_punctured_torus_contains_a_genuine_affine_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    : ∃(m:E3)(c:ℝ)(x:E3),IsFlatBlowdownPlane A m c ∧ x∈L\S ∧
      A.leaf x={y:E3|inner ℝ y m=c}\S ∧ closure (A.leaf x)={y:E3|inner ℝ y m=c}:=by
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  rcases every_blowdown_of_an_arbitrary_original_surface_has_a_nonzero_singularity_or_a_true_double_sheet_on_the_unit_sphere s normal finer sh A blow regular hits outside with other|⟨x,_,dbl⟩
  · obtain ⟨m,unit,level⟩:=raw_nonzero_singularities_share_complete_parallel_physical_planes nc nu orth a sh finer A blow regular hits outside other
    obtain ⟨z,sz,nz⟩:=other
    obtain ⟨x,xr,_,_,leaf,cl⟩:=level z sz nz
    have plane:=A.physical_full_plane_is_flat A.closedL xr unit leaf cl
    refine ⟨m,inner ℝ m z,x,plane,xr,?_,?_⟩
    · simpa only [real_inner_comm m] using leaf
    · simpa only [real_inner_comm m] using cl
  · let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
    obtain ⟨m,unit,level⟩:=raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set nc nu orth a sh finer A blow regular hits outside x dbl.1 p dbl
    obtain ⟨leaf,cl,_⟩:=level x dbl.1 p dbl
    have plane:=A.physical_full_plane_is_flat A.closedL dbl.1 unit leaf cl
    refine ⟨m,inner ℝ m x,x,plane,dbl.1,?_,?_⟩
    · simpa only [real_inner_comm m] using leaf
    · simpa only [real_inner_comm m] using cl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_blowdown_of_every_unmarked_original_embedded_minimal_punctured_torus_contains_a_genuine_affine_plane

