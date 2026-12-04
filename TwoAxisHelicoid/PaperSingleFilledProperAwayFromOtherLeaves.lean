import TwoAxisHelicoid.PaperSingleFilledSetSpatialEscape
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Bornology
open scoped Topology ContDiff

/-- The physical restriction of an actual filled one-sheet leaf to any
closed set avoiding singular points and other double leaves is proper.
The compactness of intrinsic preimages is part of the conclusion. -/
theorem BlowdownRegularAtlas.single_filled_restriction_proper_away_from_spatial_exceptions
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ y∈L, ∀ V∈𝓝 y, ∀ᶠ j in atTop, ∃ p : s.carrier, a j • coordinateToEuclidean (s.position p) ∈ V)
    {x : E3} (xr : x∈L \ S) (N : s.carrier → E3) (nc : Continuous N) (unit : ∀ p, ‖N p‖=1)
    (orth : ∀ q w, inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) w)) (N q)=0)
    (single : ∀ y∈A.leaf x, ¬ HasDoubleNormalSheets s N a l S L y) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ W : Set E3, IsClosed W → Disjoint W S →
      (∀ y∈W, y∉A.leaf x → ¬ HasDoubleNormalSheets s N a l S L y) →
      let T := (@RemovableLeafPoint.position (A.leaf x) S) ⁻¹' W
      IsProperMap (fun q : T => q.val.position) := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  let _ := A.removableLeaf_isManifold finer regular xr
  let X := @RemovableLeafPoint.position (A.leaf x) S
  have cx : Continuous X := (A.removableLeaf_position_immersion finer regular xr).1.continuous
  intro W cw dis none T
  have ct : IsClosed T := cw.preimage cx
  let j := (Subtype.val : T → RemovableLeafPoint (A.leaf x) S)
  have ej := ct.isClosedEmbedding_subtypeVal
  have cX : Continuous (X ∘ j) := cx.comp ej.continuous
  refine isProperMap_iff_isCompact_preimage.mpr ⟨cX,?_⟩
  intro B compactB
  let K := (X ∘ j) ⁻¹' B
  have closed : IsClosed (j '' K) := ej.isClosedMap _ (compactB.isClosed.preimage cX)
  apply ej.isEmbedding.isCompact_iff.mpr
  by_contra ncK
  have subB : X '' (j '' K) ⊆ B := by rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩; exact hq
  have subW : X '' (j '' K) ⊆ W := by rintro _ ⟨_,⟨q,_,rfl⟩,rfl⟩; exact q.property
  rcases A.closed_single_filled_set_spatial_escape finer regular hits xr N nc unit orth single (j '' K) closed ncK with ub|⟨y,cy,alt⟩
  · exact ub (compactB.isBounded.subset subB)
  · have yw := closure_minimal subW cw cy
    rcases alt with ys|⟨_,off,h⟩
    · exact disjoint_left.mp dis yw ys
    · exact none y yw off h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_filled_restriction_proper_away_from_spatial_exceptions
