import TwoAxisHelicoid.PaperRawDoublePlaneLamination
import TwoAxisHelicoid.PaperRawRemovableDoubleLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- In the presence of one nonzero singular point, all nonzero singular
points of the raw blowdown lie on full parallel physical limit planes.
Each associated punctured plane is one actual double leaf. -/
theorem raw_nonzero_singularities_share_complete_parallel_physical_planes
    {s:PaperSurface} {N:s.carrier→E3}
    (hN_cont:Continuous N) (hN_unit:∀ p,‖N p‖=1)
    (hN_perp:∀ q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫=0)
 (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) :
  (∃ o ∈ S, o ≠ 0) → ∃ n : E3, ‖n‖ = 1 ∧
    ∀ o ∈ S, o ≠ 0 → ∃ x ∈ L \ S,
      HasPuncturedMinimalDiskAt (A.leaf x) o ∧
      (∀ z ∈ A.leaf x, HasDoubleNormalSheets s N a l S L z) ∧
      A.leaf x = {z:E3 | inner ℝ n z = inner ℝ n o} \ S ∧
      closure (A.leaf x) = {z:E3 | inner ℝ n z = inner ℝ n o} := by
  rintro ⟨o,so,nz⟩
  have atSingular (w:E3) (sw:w∈S) (wn:w≠0) :
      ∃ y ∈ L \ S, HasPuncturedMinimalDiskAt (A.leaf y) w ∧
        ∀ z∈A.leaf y,HasDoubleNormalSheets s N a l S L z := by
    obtain ⟨D,⟨⟨y,yr,rfl⟩,hd⟩,_⟩ := raw_blowdown_nonzero_singular_has_unique_smoothly_extending_leaf
      s a shrinks finer A blowup regular hits outside sw wn
    exact ⟨y,yr,hd,raw_removable_leaf_double_throughout s hN_cont hN_unit hN_perp a shrinks finer A
      blowup regular hits outside sw wn yr hd⟩
  obtain ⟨x,xr,_,dx⟩ := atSingular o so nz
  let p : IntrinsicBlowdownLeaf A x := ⟨x,A.mem_leaf_self x⟩
  obtain ⟨n,un,all⟩ := raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set
    hN_cont hN_unit hN_perp a shrinks finer A blowup regular hits outside x xr p (dx _ p.mem_leaf)
  refine ⟨n,un,?_⟩
  intro w sw wn
  obtain ⟨y,yr,hd,dy⟩ := atSingular w sw wn
  let q : IntrinsicBlowdownLeaf A y := ⟨y,A.mem_leaf_self y⟩
  obtain ⟨leaf,closed,_⟩ := all y yr q (dy _ q.mem_leaf)
  let t : RemovableLeafPoint (A.leaf y) S := ⟨w,Or.inr ⟨sw,hd⟩⟩
  have hw : w ∈ closure (A.leaf y) := A.filled_leaf_position_mem_regular_closure t
  rw [closed] at hw
  change inner ℝ n w = inner ℝ n y at hw
  exact ⟨y,yr,hd,dy,hw ▸ leaf,hw ▸ closed⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_nonzero_singularities_share_complete_parallel_physical_planes
