import TwoAxisHelicoid.PaperFilledAffinePlanesShareDirection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
variable {A : BlowdownRegularAtlas s a l S L}

theorem FilledLeafAffinePlane.same_height_iff {x y : E3}
    (P : FilledLeafAffinePlane A x) (Q : FilledLeafAffinePlane A y)
    (xr : x ∈ L \ S) (yr : y ∈ L \ S) (w z : E3) :
    inner ℝ P.normal w = inner ℝ P.normal z ↔ inner ℝ Q.normal w = inner ℝ Q.normal z := by
  rw [← sub_eq_zero,← inner_sub_right,← sub_eq_zero (a:=inner ℝ Q.normal w),← inner_sub_right]
  exact ⟨P.parallel_to Q xr yr,Q.parallel_to P yr xr⟩

theorem FilledLeafAffinePlane.regular_leaf_eq {x : E3} (P : FilledLeafAffinePlane A x)
    (xr : x ∈ L \ S)
    (regular : ∀ y : E3, y ∉ S → inner ℝ P.normal y = inner ℝ P.normal x →
      ∃ q : RemovableLeafPoint (A.leaf x) S, q.position = y) :
    A.leaf x = {z : E3 | inner ℝ P.normal z = inner ℝ P.normal x} \ S := by
  ext y
  constructor
  · intro hy
    exact ⟨P.flat ⟨y,Or.inl hy⟩,(A.leaf_subset_regular xr hy).2⟩
  · rintro ⟨eq,ns⟩
    obtain ⟨q,rfl⟩ := regular y ns eq
    exact q.lies.resolve_right (fun h => ns h.1)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FilledLeafAffinePlane.same_height_iff
#print axioms TwoAxisHelicoid.Paper.FilledLeafAffinePlane.regular_leaf_eq
