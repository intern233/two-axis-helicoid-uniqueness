import TwoAxisHelicoid.PaperActualSinglePointWeightedTiltControl
import TwoAxisHelicoid.PaperGenuineHeightPairCrossesBothSides
import TwoAxisHelicoid.PaperSingleSheetTracksExactPhysicalHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

set_option maxHeartbeats 1000000

/-- At every regular point with genuine height-pair coordinates on a single
leaf, the original surfaces realize the exact limit height, at points whose
positions and weighted physical normal tilts have any prescribed accuracies. -/
theorem BlowdownRegularAtlas.original_realizes_exact_height_and_tilt_at_regular_chart
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (xr:x∈L \ S)
    (regular:∀ y∉S,∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {N:E3→E3} (orig:IsGeometricUnitNormalField s.image N) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ p : RemovableLeafPoint (A.leaf x) S,
      p.position ∈ A.leaf x →
      let X := fun q => coordinateToEuclidean (s.position q)
      ¬HasDoubleNormalSheets s (N ∘ X) a l S L p.position →
      ∀ (g:E3→ℝ) (_ : Continuous g) (v:RemovableLeafPoint (A.leaf x) S→ℝ),
        IsLocalHomeomorphOn (fun q => (g q.position,v q)) {p} → ∀ m : RawSpatialCoordinates,
        let W := fun (y n:E3) => (1+‖y‖)*‖coordinateToEuclidean (surfaceCartesianEquiv n ⨯₃ m)‖
        ∀ r>0, ∀ ε>0, ∀ᶠ j in (l:Filter ℕ), ∃ q:s.carrier,
          dist (a j • X q) p.position<r ∧ g (a j • X q)=g p.position ∧
          |W (a j • X q) (N (X q)) - W p.position (h.normal p)| < ε := by
  let _ := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
  intro h p hp X single g cg v coord m W r rp ε ep
  obtain ⟨nc,un,ort⟩ := original_geometric_normal_in_physical_chart s (M:=s.image) rfl orig
  obtain ⟨d,dp,tilt⟩ := A.uniform_original_weighted_tilt_at_single_point finer xr regular hits outside orig h p hp single m ε ep
  have cross := A.filled_height_pair_gives_regular_spatial_level_crossings finer regular xr g v p hp coord
  have pr := A.leaf_subset_regular xr hp
  have pts := A.actual_exact_scalar_level_near_single_sheet_crossing finer pr (regular _ pr.2)
    hits outside (N ∘ X) nc un ort single cg cross (min r d) (lt_min rp dp)
  filter_upwards [pts,tilt] with j exactPoints bound
  obtain ⟨q,loc,eq⟩ := exactPoints
  exact ⟨q,lt_of_lt_of_le loc (min_le_left ..),eq,bound q (lt_of_lt_of_le loc (min_le_right ..))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.original_realizes_exact_height_and_tilt_at_regular_chart
