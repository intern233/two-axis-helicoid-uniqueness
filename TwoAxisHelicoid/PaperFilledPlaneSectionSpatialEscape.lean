import TwoAxisHelicoid.PaperSingleFilledSetSpatialEscape
import TwoAxisHelicoid.PaperNegativeFilledLeafHasNoCompactHeightComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Bornology Matrix
open scoped Topology ContDiff

/-- For every affine plane, each component of its physical intersection
with a filled one-sheet leaf is unbounded or accumulates in the same
plane on a singularity or on a different true double leaf. -/
theorem BlowdownRegularAtlas.single_filled_plane_component_spatial_escape
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y∈L, ∀ V∈𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ y∉L, ∃ V∈𝓝 y, ∀ᶠ j in atTop, ∀ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xr : x∈L \ S) (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖=1)
    (orth : ∀ q w, inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) w)) (N q)=0)
    (single : ∀ y∈A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y) (shrinks : Tendsto a atTop (𝓝 0)) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ m : RawSpatialCoordinates, ∀ p : RemovableLeafPoint (A.leaf x) S,
      let z := m ⬝ᵥ RemovableLeafPoint.cartesian p
      let K := connectedComponentIn {q | m ⬝ᵥ RemovableLeafPoint.cartesian q = z} p
      let V := RemovableLeafPoint.position '' K
      ¬ IsBounded V ∨ ∃ y∈closure V, m ⬝ᵥ surfaceCartesianEquiv y = z ∧
        (y∈S ∨ (y∈L \ S ∧ y∉A.leaf x ∧ HasDoubleNormalSheets s N a l S L y)) := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  let _ := A.removableLeaf_isManifold finer regular xr
  let _ := (A.removableLeaf_connected_countable finer regular xr).1
  intro m p z K V
  let X := @RemovableLeafPoint.position (A.leaf x) S
  let H := fun y : E3 => m ⬝ᵥ surfaceCartesianEquiv y
  have cH : Continuous H := by
    simpa only [H,Function.comp_def,physicalHeightCovector_apply] using
      (physicalHeightCovector m).continuous.comp surfaceCartesianEquiv.continuous
  have cX : Continuous X := (A.removableLeaf_position_immersion finer regular xr).1.continuous
  let T := {q | H (X q) = z}
  have closedT : IsClosed T := isClosed_eq (cH.comp cX) continuous_const
  have closed : IsClosed K := by
    change IsClosed (connectedComponentIn T p)
    rw [connectedComponentIn_eq_image (show p∈T from rfl)]
    exact closedT.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  obtain ⟨h⟩ := A.single_leaf_filled_exact_conormal finer regular hits outside xr N nc unit orth single shrinks
  have ncK := (A.filled_leaf_actual_signed_height_pairs finer regular xr h m).no_compact_component
    (by simpa only [Function.comp_def,physicalHeightCovector_apply] using (physicalHeightCovector m).continuous.comp h.continuous_primitive)
    (A.removableLeaf_noncompact finer regular xr) p
  rcases A.closed_single_filled_set_spatial_escape finer regular hits xr N nc unit orth single K closed ncK with ub|⟨y,cy,alt⟩
  · exact Or.inl ub
  · refine Or.inr ⟨y,cy,?_,alt⟩
    have pl : V ⊆ {w | H w = z} := by
      rintro _ ⟨q,hq,rfl⟩
      exact connectedComponentIn_subset T p hq
    exact closure_minimal pl (isClosed_eq cH continuous_const) cy
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_filled_plane_component_spatial_escape
