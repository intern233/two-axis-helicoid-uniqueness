import TwoAxisHelicoid.PaperEveryNonflatLeafAboveARegularPositiveFlatFaceWithNoPositiveSingularitiesHasAHighestEntirelyRegularPlaneAndEveryFiniteClusterPointIsRegular
import TwoAxisHelicoid.PaperActualLeafClosureCompleteness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The same actual nonflat leaf carries its own complete first fundamental
form and lies strictly above a maximal genuine flat plane whose entire
affine plane is regular. No properness of this leaf is assumed. -/
theorem a_nonflat_leaf_beyond_a_positive_face_on_a_singularity_free_side_is_intrinsically_complete_above_its_highest_regular_flat_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(central:IsFlatBlowdownPlane A m 0)(below:∀w∈S,inner ℝ w m≤0)
    {b:ℝ}(bp:0<b)(face:IsFlatBlowdownPlane A m b)
    {x:E3}(xr:x∈L\S)(xp:b< inner ℝ x m)(gap:¬IsFlatBlowdownPlane A m (inner ℝ x m)):
    letI:=A.intrinsicLeafTopology xr
    letI:=A.intrinsicLeafChartedSpace xr
    letI:=A.intrinsicLeaf_isManifold xr
    letI:=A.intrinsicLeaf_hausdorff xr
    letI:=(A.intrinsicLeaf_countability xr).1
    DifferentialGeometry.RiemannianMetricComplete (A.intrinsicLeafInducedMetric xr) ∧
    ∃c:ℝ,b≤c ∧ c< inner ℝ x m ∧ IsFlatBlowdownPlane A m c ∧
      (∀d:ℝ,IsFlatBlowdownPlane A m d→d≤c) ∧
      (∀z:E3,inner ℝ z m=c→z∈L\S) ∧ (∀z∈A.leaf x,c< inner ℝ z m) ∧ closure (A.leaf x)⊆L\S:=by
  have result:=any_nonflat_leaf_above_a_positive_flat_face_on_a_singularity_free_side_has_an_entirely_regular_highest_plane_and_only_regular_finite_cluster_points s fine sh A blow reg hits off central below bp face xr.1 xp gap
  have cl:closure (A.leaf x)⊆L\S:=by
    obtain ⟨_,_,_,_,_,_,_,closed⟩:=result
    exact closed
  exact ⟨A.intrinsicLeaf_complete_of_closure_disjoint xr fine reg hits off (Set.disjoint_left.mpr (fun _ zc=> (cl zc).2)),result⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonflat_leaf_beyond_a_positive_face_on_a_singularity_free_side_is_intrinsically_complete_above_its_highest_regular_flat_plane
