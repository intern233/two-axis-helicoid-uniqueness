import TwoAxisHelicoid.PaperRawDoublePlaneLamination
import TwoAxisHelicoid.PaperConnectedPhysicalHeightGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

/-- Every other regular leaf lies strictly on one side of a whole planar
leaf, even when the plane contains an arbitrary raw singular set. -/
theorem BlowdownRegularAtlas.whole_punctured_plane_strictly_separates_other_leaves
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x y n:E3} (yr:y∈L \ S)
    (plane:A.leaf x={z:E3 | inner ℝ n z=inner ℝ n x} \ S)
    (other:A.leaf y ≠ A.leaf x) :
    (∀z∈A.leaf y, inner ℝ n x < inner ℝ n z) ∨
      (∀z∈A.leaf y, inner ℝ n z < inner ℝ n x) := by
  apply continuous_connected_set_avoiding_height_lies_on_one_side
    (A.leaf_isConnected y).isPreconnected (innerSL ℝ n).continuous (A.mem_leaf_self y)
  intro z hz eq
  have zx : z ∈ A.leaf x := by rw [plane]; exact ⟨eq,(A.leaf_subset_regular yr hz).2⟩
  exact (A.leaf_eq_or_disjoint y x).elim other (fun dis => Set.disjoint_left.mp dis hz zx)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.whole_punctured_plane_strictly_separates_other_leaves
