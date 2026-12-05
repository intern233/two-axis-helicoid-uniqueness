import TwoAxisHelicoid.PaperGenuineFlatPlanesOfMarkedSupports
import TwoAxisHelicoid.PaperEveryIdealAngleSeesGivenFlatCentralPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- At every regular point with double sheets the entire plane at its
height relative to a given central flat plane is a genuine atlas plane.
Consequently all sheets in every complementary slab have multiplicity one. -/
theorem raw_double_sheet_point_yields_flat_plane_at_its_own_height
    (s:PaperSurface)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {N:s.carrier→E3}(nc:Continuous N)(un:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(fp:IsFlatBlowdownPlane A m 0){x:E3}(dbl:HasDoubleNormalSheets s N a l S L x):
    IsFlatBlowdownPlane A m (inner ℝ x m):=by
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  obtain ⟨n,unit,all⟩:=raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set nc un orth
    a shrinks finer A blowup regular hits outside x dbl.1 p dbl
  have data:=all x dbl.1 p dbl
  have f:=A.physical_full_plane_is_flat A.closedL dbl.1 unit data.1 data.2.1
  rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shrinks finer A blowup regular hits outside f fp with eq|eq
  · subst n;simpa only [real_inner_comm m x] using f
  · subst n;simpa only [neg_neg,inner_neg_left,real_inner_comm m x] using flat_plane_neg_normal A f
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_double_sheet_point_yields_flat_plane_at_its_own_height
