import TwoAxisHelicoid.PaperRawPolarSingularSetOnCoordinateAxis
import TwoAxisHelicoid.PaperEveryDoubleSheetHeightIsGenuinelyFlat
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Start at any height of the physical foliation. -/
theorem a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (closed:IsClosed L){m:E3}{c:ℝ}(equator:IsFlatBlowdownPlane A m c):
    ∀z∈S,z≠0 → IsFlatBlowdownPlane A m (inner ℝ z m):=by
  intro z sz nz
  obtain ⟨N,nc,nu,orth⟩:=punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨n,unit,all⟩:=raw_nonzero_singularities_share_complete_parallel_physical_planes
    nc nu orth a shrinks finer A blowup regular hits outside ⟨z,sz,nz⟩
  obtain ⟨x,xr,_,_,leaf,cl⟩:=all z sz nz
  have fp:=A.physical_full_plane_is_flat closed xr unit leaf cl
  have par:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shrinks finer A
    blowup regular hits outside fp equator
  rcases par with eq|neg
  · simpa only [eq,real_inner_comm m z] using fp
  · rw [neg] at fp
    simpa only [neg_neg,inner_neg_left,real_inner_comm m z] using flat_plane_neg_normal A fp

/-- Each genuine double point belongs to the entire parallel plane at its own height. -/
theorem a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet
    (s:PaperSurface)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {N:s.carrier→E3}(nc:Continuous N)(un:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}{c:ℝ}(fp:IsFlatBlowdownPlane A m c){x:E3}(dbl:HasDoubleNormalSheets s N a l S L x):
    IsFlatBlowdownPlane A m (inner ℝ x m):=by
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  obtain ⟨n,unit,all⟩:=raw_all_double_leaves_are_parallel_planes_minus_raw_singular_set nc un orth
    a shrinks finer A blowup regular hits outside x dbl.1 p dbl
  have data:=all x dbl.1 p dbl
  have f:=A.physical_full_plane_is_flat A.closedL dbl.1 unit data.1 data.2.1
  rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a shrinks finer A blowup regular hits outside f fp with eq|eq
  · subst n;simpa only [real_inner_comm m x] using f
  · subst n;simpa only [neg_neg,inner_neg_left,real_inner_comm m x] using flat_plane_neg_normal A f
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity
#print axioms TwoAxisHelicoid.Paper.a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet
