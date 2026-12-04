import TwoAxisHelicoid.PaperLowLeafSupportSquares
import TwoAxisHelicoid.PaperSingleCompactParameterTracking
import TwoAxisHelicoid.PaperTrackedSquaresBarUniformArcs

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- A spatial arc entering the open side from a regular support point of
a multiplicity-one leaf is crossed by the approximating original surfaces
even when the arc itself varies uniformly along their filter. -/
theorem BlowdownRegularAtlas.raw_single_leaf_blocks_uniform_arcs_from_regular_support
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ y∉S,∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) q≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (un:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ) (split:∀ v:E3,‖v‖≤‖P v‖+|T v|)
    (side:∀ y∈A.leaf x,0<T y ∧ ¬HasDoubleNormalSheets s N a l S L y)
    (γ:C(unitInterval,E3)) (γ':ℕ→C(unitInterval,E3)) (conv:TendstoUniformly (fun j t=>γ' j t) γ (l:Filter ℕ))
    (ns:γ 0∉S) (zero:T (γ 0)=0) (contact:γ 0∈closure (A.leaf x)) (positive:∀ t:unitInterval,0<t → 0<T (γ t)) :
    ∀ᶠ j in (l:Filter ℕ),∃ t,γ' j t∈range (fun q:s.carrier=>a j • coordinateToEuclidean (s.position q)) := by
  obtain ⟨w,wp,squares⟩:=A.one_sided_leaf_has_arbitrarily_low_support_squares finer reg ns
    (regular _ ns) hits outside P T split (fun y hy=>(side y hy).1) zero contact
  apply low_tracked_squares_block_uniformly_approaching_arcs _ P T split γ γ' conv zero positive wp
  intro h hp
  obtain ⟨D,hD,re,im⟩:=squares h hp
  have regs(t:unitInterval×unitInterval):D t∈L \ S:=A.leaf_subset_regular reg (hD t).1
  obtain ⟨d,ud,source⟩:=raw_single_sheet_compact_parameters_track_uniformly finer A D regs
    (fun t=>regular _ (regs t).2) (fun t=>hits _ (regs t).1) N nc un orth (fun t=>(side _ (hD t).1).2)
  exact ⟨D,d,fun z=>(hD z).2,re,im,ud,Eventually.of_forall source⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.raw_single_leaf_blocks_uniform_arcs_from_regular_support
