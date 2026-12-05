import TwoAxisHelicoid.PaperEveryGenuineRawAtlasOfAShallowMaterialBarrierSequenceHasTheActualRegularFlatOffsetLeafAndItsExpandingSingularityFreeRegion
import TwoAxisHelicoid.PaperOnePositiveRegularFlatPlaneInAnyGenuineRawAtlasMakesAllOriginalMaterialNormalsAndCurvaturesConvergeUniformlyOnEveryCompactSetInTheWholeNonnegativeHalfspaceAwayFromTheOrigin
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- For either sign of the genuine material offset, controls on each
compact window apply all the way across its whole halfspace. -/
theorem every_raw_extraction_of_a_signed_material_barrier_sequence_has_vanishing_curvature_and_parallel_normal_lines_in_the_entire_signed_halfspace
    (s:PaperSurface){d:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s d l S L)
    (fine:(l:Filter ℕ)≤atTop)(sh:Tendsto d atTop (𝓝 0))
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>d i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>d i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∉V)
    (core:s.carrier){m:E3}(unit:‖m‖=1){σ:ℝ}(sg:σ=1 ∨ σ= -1)(ψ:ℕ→ℂ→s.carrier)
    (anchor:∀i,d i • coordinateToEuclidean (s.position (ψ i 0))=σ • m)
    (bar:∀K>0,∀η>0,∀ᶠ i in atTop,
        let X:=fun p=>d i • coordinateToEuclidean (s.position p)
        let g:=fun z=>inner ℝ m (X (ψ i z))
        ContinuousOn (ψ i) (ball 0 K) ∧ (∀z∈ball (0:ℂ) K,AnalyticAt ℝ g z) ∧
        ∀z∈ball (0:ℂ) K,|g z-σ|<η ∧ X (ψ i z)=concentrationPlaneInclusion unit z+g z • m)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){K:Set E3}(ck:IsCompact K)(nk:(0:E3)∉K)
    (levels:∀z∈K,0≤σ*inner ℝ z m){η:ℝ}(ep:0<η):
    ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,d i • coordinateToEuclidean (s.position q)∈K→
      surfaceCurvatureScale s.position q<η*d i ∧
      (‖N (coordinateToEuclidean (s.position q))-m‖<η ∨ ‖N (coordinateToEuclidean (s.position q))+m‖<η):=by
  obtain ⟨_,face,regular,_⟩:=any_genuine_atlas_of_an_ordinary_shallow_original_barrier_sequence_contains_its_true_regular_offset_leaf_and_expanding_singularity_free_region s A fine sh blow reg hits off unit sg ψ anchor bar
  rcases sg with rfl|rfl
  · exact one_positive_regular_flat_plane_controls_all_original_curvature_and_normal_lines_on_every_compact_window_of_the_entire_nonnegative_halfspace s fine sh A blow reg hits off core zero_lt_one face (fun v vh=>(regular v vh).2) normal ck nk (by simpa only [one_mul] using levels) ep
  · have pos:IsFlatBlowdownPlane A (-m) 1:=by simpa only [neg_neg] using flat_plane_neg_normal A face
    have none(v:E3)(vh:inner ℝ v (-m)=1):v∉S:=by
      rw [inner_neg_right] at vh
      exact (regular v (by linarith)).2
    have side:∀v∈K,0≤ inner ℝ v (-m):=by simpa only [inner_neg_right,neg_one_mul] using levels
    have out:=one_positive_regular_flat_plane_controls_all_original_curvature_and_normal_lines_on_every_compact_window_of_the_entire_nonnegative_halfspace s fine sh A blow reg hits off core zero_lt_one pos none normal ck nk side ep
    filter_upwards [out] with i hi q qk
    obtain ⟨bound,sign⟩:=hi q qk
    exact ⟨bound,by simpa only [sub_neg_eq_add,←sub_eq_add_neg,or_comm] using sign⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_raw_extraction_of_a_signed_material_barrier_sequence_has_vanishing_curvature_and_parallel_normal_lines_in_the_entire_signed_halfspace
