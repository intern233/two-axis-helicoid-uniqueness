import TwoAxisHelicoid.PaperRemovableLeafCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology

/-- A shared actual filled spatial point determines the same original leaf,
including when the shared point is a singularity of the raw blowdown. -/
theorem BlowdownRegularAtlas.filled_leaves_sharing_a_spatial_point_coincide
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x y : E3} (xr : x ∈ L \ S) (yr : y ∈ L \ S)
    (p : RemovableLeafPoint (A.leaf x) S) (q : RemovableLeafPoint (A.leaf y) S)
    (shared : p.position = q.position) : A.leaf x = A.leaf y := by
  by_cases sing : p.position ∈ S
  · have px := p.lies.resolve_left (fun h => (A.leaf_subset_regular xr h).2 sing)
    have qy := q.lies.resolve_left (fun h => (A.leaf_subset_regular yr h).2 (shared ▸ sing))
    exact A.unique_leaf_of_punctured_minimal_disks sing xr yr px.2 (shared ▸ qy.2)
  · have px := p.lies.resolve_right (fun h => sing h.1)
    have qy := q.lies.resolve_right (fun h => sing (shared ▸ h.1))
    rcases A.leaf_eq_or_disjoint x y with eq|apart
    · exact eq
    · exact (Set.disjoint_left.mp apart px (shared ▸ qy)).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaves_sharing_a_spatial_point_coincide
