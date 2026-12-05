import TwoAxisHelicoid.PaperFilledAffinePlanesShareDirection
import Mathlib.Topology.Compactness.Lindelof
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology

/-- The raw singular set has at most countable intersection with each
genuine filled affine plane, for any configuration of other leaves. -/
theorem FilledLeafAffinePlane.countable_singular_slice
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} {A:BlowdownRegularAtlas s a l S L}
    (finer:(l:Filter ℕ)≤atTop)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ k in atTop,∀ p:s.carrier,
      a k • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a k • s.position q) p≤B)
    {x:E3} (xr:x∈L \ S) (P:FilledLeafAffinePlane A x) :
    (S ∩ {z : E3 | inner ℝ P.normal z = inner ℝ P.normal x}).Countable := by
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  let _ := (A.removableLeaf_connected_countable finer regular xr).2.2
  let X := @RemovableLeafPoint.position (A.leaf x) S
  let T := X ⁻¹' S
  have disc := (A.removableLeaf_punctures_closed_discrete finer regular xr).2.1
  have count : T.Countable := (HereditarilyLindelofSpace.isLindelof T).countable_of_isDiscrete disc
  apply ((count.image X).union (countable_singleton (0:E3))).mono
  rintro z ⟨sz,hz⟩
  by_cases zz : z = 0
  · exact Or.inr zz
  · obtain ⟨q,rfl⟩ := P.covers z zz hz
    exact Or.inl ⟨q,sz,rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FilledLeafAffinePlane.countable_singular_slice
