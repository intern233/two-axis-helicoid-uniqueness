import TwoAxisHelicoid.PaperSingleSheetShortOriginalPaths
import TwoAxisHelicoid.PaperUniformClosedLoopTracking

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold

/-- Every continuous closed loop on the actual image of a single blowdown
leaf, with its given parametrization, is approximated uniformly by a genuine
closed loop on the original unscaled source along the same ultrafilter. -/
theorem BlowdownRegularAtlas.original_surface_uniformly_tracks_closed_leaf_loops
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ v∉L,∃ V∈𝓝 v,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y)
    (γ:C(unitInterval,E3)) (closed:γ 0=γ 1) (onLeaf:∀ t,γ t∈A.leaf x) (ε:ℝ) (ep:0<ε) :
    ∀ᶠ j in (l:Filter ℕ),∃ α:C(unitInterval,s.carrier),α 0=α 1 ∧
      ∀ t,dist (a j • coordinateToEuclidean (s.position (α t))) (γ t)<ε := by
  have nonempty:Nonempty s.carrier:=by
    obtain ⟨j,⟨p,_⟩⟩:=(hits x reg.1 univ (by simp)).exists
    exact ⟨p⟩
  let _:=nonempty
  apply uniformly_track_closed_loop_from_short_original_paths (fun j p=>a j • coordinateToEuclidean (s.position p)) γ closed _ _ ε ep
  · intro t r rp
    exact finer (hits (γ t) (A.leaf_subset_regular reg (onLeaf t)).1 (ball _ r) (ball_mem_nhds _ rp))
  · intro t e hp
    have rt:=A.leaf_subset_regular reg (onLeaf t)
    exact actual_single_sheet_eventually_joins_nearby_original_points finer A rt (regular _ rt.2) hits outside N nc unit orth (single _ (onLeaf t)) e hp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.original_surface_uniformly_tracks_closed_leaf_loops
