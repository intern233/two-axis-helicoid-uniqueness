import TwoAxisHelicoid.PaperUnboundedCoincidentCompanionGapsAtANonzeroSingularityForceArbitrarilyLongMaterialDetoursBetweenNearbySamplesInEverySingleContainingBallComponent
import TwoAxisHelicoid.PaperEveryBoundedNonflatLeafOfAnyUnmarkedOriginalBlowdownHasANonzeroGenuineFaceSingularityWhereTheEntireRealLineOfTrueMaterialCompanionDifferencesIsAttained
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold NNReal
/-- The original finite-topology surface would have two arbitrarily near points in a single arbitrarily small extrinsic ball component for which every actual return inside that ball costs arbitrarily large physical length. The same nonzero singular face point works at all scales. -/
theorem every_bounded_nonflat_leaf_of_an_unmarked_original_blowdown_forces_arbitrarily_large_material_detours_in_arbitrarily_small_connected_balls_at_one_nonzero_singular_face_point
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (bound:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H):
    ∃x∈S,inner ℝ x n≠0 ∧ x≠0 ∧ IsFlatBlowdownPlane A n (inner ℝ x n) ∧
      UnboundedLocalMaterialDetoursAt (fun i (w:s.carrier)=>a i • coordinateToEuclidean (s.position w)) (l:Filter ℕ) x:=by
  obtain ⟨x,xs,height,nz,flat,K,Y,_,kc,_,_,_,law,gaps⟩:=a_bounded_nonflat_leaf_of_any_original_blowdown_forces_every_real_coincident_point_companion_difference_at_one_nonzero_face_singularity s finer sh A blow regular hits outside central yr gap bound
  refine ⟨x,xs,height,nz,flat,?_⟩
  exact all_real_coincident_point_companion_gaps_at_a_nonzero_singularity_force_unbounded_material_detours_inside_every_arbitrarily_small_connected_spatial_ball s central.1 kc (fun p u off dx=>⟨(law p u off dx).1,fun v=>((law p u off dx).2 v).2.le⟩) A.positive sh finer nz (blow x xs) gaps
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_bounded_nonflat_leaf_of_an_unmarked_original_blowdown_forces_arbitrarily_large_material_detours_in_arbitrarily_small_connected_balls_at_one_nonzero_singular_face_point
