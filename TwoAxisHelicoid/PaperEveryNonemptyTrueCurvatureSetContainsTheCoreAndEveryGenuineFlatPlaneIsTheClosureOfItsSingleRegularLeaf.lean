import TwoAxisHelicoid.PaperBlowdownSingularOrigin
import TwoAxisHelicoid.PaperEveryFlatLevelWithASingleSingularityIsOneDensePuncturedLeaf
import TwoAxisHelicoid.PaperAnyFlatCentralPlaneOfAnArbitraryPuncturedTorusBlowdownContainsAtMostTwoNonzeroSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- One original curvature concentration anywhere forces a curved
original material point, which collapses into the core at all dilations. -/
theorem any_nonempty_genuine_curvature_set_of_an_unmarked_original_blowdown_contains_the_collapsed_core
    (s:PaperSurface){a:ℕ→ℝ}(positive:∀i,0<a i)(shrinks:Tendsto a atTop (𝓝 0))
    {S:Set E3}(any:S.Nonempty)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B): (0:E3)∈S:=by
  obtain ⟨x,xs⟩:=any
  obtain ⟨i,p,_,curv⟩:=(blow x xs univ univ_mem 0).exists
  have eq:surfaceCurvatureScale (fun q=>a i • s.position q) p=surfaceCurvatureScale s.position p/a i:=by
    simpa only [sub_zero] using positive_surface_dilation_curvature s.regular_charts s.minimal (positive i) 0 p
  have curved:0<surfaceCurvatureScale s.position p:=(div_pos_iff_of_pos_right (positive i)).mp (eq ▸ curv)
  have positiveLimit : Tendsto a atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨shrinks,Eventually.of_forall positive⟩
  have inverse := tendsto_inv_nhdsGT_zero.comp positiveLimit
  have diverges := inverse.const_mul_atTop curved
  have actual : Tendsto (fun n => surfaceCurvatureScale (fun q => a n • s.position q) p) atTop atTop := by
    have equal (n : ℕ) : surfaceCurvatureScale (fun q => a n • s.position q) p=
        surfaceCurvatureScale s.position p*(a n)⁻¹ := by
      simpa only [sub_zero,div_eq_mul_inv] using positive_surface_dilation_curvature
        s.regular_charts s.minimal (positive n) 0 p
    simpa only [equal,Function.comp_def] using diverges
  have converges : Tendsto (fun n => a n • coordinateToEuclidean (s.position p)) atTop (𝓝 (0:E3)) := by
    simpa only [zero_smul] using shrinks.smul_const (coordinateToEuclidean (s.position p))
  exact curvature_blowup_seed_mem_singular regular (fun _ => p) converges actual

/-- Every genuine flat plane of an unmarked blowdown has a single
regular leaf and is its full closure, including all curvature points. -/
theorem every_genuine_flat_level_of_any_unmarked_original_blowdown_is_the_closure_of_one_regular_punctured_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A n c){q:E3}(qr:q∈L \ S)(qh:inner ℝ q n=c):
    A.leaf q={x:E3|inner ℝ x n=c}\S ∧ closure (A.leaf q)={x:E3|inner ℝ x n=c}:=by
  let D:={x:E3|inner ℝ x n=c}
  have count:(S∩D).Countable:=flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside flat
  have leaf:=raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside qr flat.1
    (flat.2.2.2 q qr qh) (isPathConnected_plane_sdiff_of_countable_slice flat.1 (qh.symm ▸ count)).isConnected.isPreconnected
  rw [qh] at leaf
  refine ⟨leaf,Subset.antisymm (closure_minimal (leaf ▸ sdiff_subset) (isClosed_eq (continuous_id.inner continuous_const) continuous_const)) ?_⟩
  have dense:=physical_affine_plane_is_in_closure_of_plane_off_one_dimensional_set (S:=S∩D) (by rw [count.dimH_zero];norm_num) flat.1 c
  have turn:{z:E3|inner ℝ n z=c}=D:=by ext z;change inner ℝ n z=c ↔ inner ℝ z n=c;rw [real_inner_comm n z]
  rw [turn] at dense
  have diff:D\(S∩D)=D\S:=by ext z;simp only [Set.mem_sdiff,Set.mem_inter_iff];tauto
  rw [diff] at dense
  exact leaf.symm ▸ dense
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_nonempty_genuine_curvature_set_of_an_unmarked_original_blowdown_contains_the_collapsed_core
#print axioms TwoAxisHelicoid.Paper.every_genuine_flat_level_of_any_unmarked_original_blowdown_is_the_closure_of_one_regular_punctured_plane
