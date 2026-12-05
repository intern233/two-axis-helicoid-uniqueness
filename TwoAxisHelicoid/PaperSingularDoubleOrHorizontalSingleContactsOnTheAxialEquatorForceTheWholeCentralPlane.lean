import TwoAxisHelicoid.PaperOneAffineFlatLevelDeterminesEveryNonzeroSingularAndRegularDoubleLevel
import TwoAxisHelicoid.PaperSingleFlatLeafPlaneExtension
import TwoAxisHelicoid.PaperIndividuallyFlatLeavesFillPlanes
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- At a plane parallel to one known flat level, a nonzero contact is
sufficient if it is singular, a genuine double sheet, or a regular leaf of
constant height. This applies at any tested height, including zero. -/
theorem a_nonzero_singular_double_or_flat_regular_contact_at_a_parallel_height_forces_that_entire_flat_level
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
    {m:E3}{h:ℝ}(seed:IsFlatBlowdownPlane A m h){x:E3}(nz:x≠0)
    (contact:x∈S ∨ HasDoubleNormalSheets s N a l S L x ∨
      (x∈L \ S ∧ ∀z∈A.leaf x,∀v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) m=0)):
    IsFlatBlowdownPlane A m (inner ℝ x m):=by
  have singular:=a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s finer shrinks A blowup regular hits outside A.closedL seed
  rcases contact with hit|dbl|⟨xr,flat⟩
  · exact singular x hit nz
  · exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s finer shrinks A blowup regular hits outside nc un orth seed dbl
  by_cases found:∃z∈S,z≠0 ∧ inner ℝ z m=inner ℝ x m
  · obtain ⟨z,hz,nonzero,height⟩:=found
    exact height ▸ singular z hz nonzero
  have cnt:(S ∩ {y:E3|inner ℝ y m=inner ℝ x m}).Countable:=
    (countable_singleton (0:E3)).mono (fun z hz=>by
      by_contra ne
      exact found ⟨z,hz.1,ne,hz.2⟩)
  have fill:=raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside xr seed.1 flat
    (isPathConnected_plane_sdiff_of_countable_slice seed.1 cnt).isConnected.isPreconnected
  refine ⟨seed.1,?_,⟨x,xr,rfl⟩,?_⟩
  · intro y hy
    by_cases sy:y∈S
    · by_contra notL
      obtain ⟨V,v,out⟩:=outside _ notL
      obtain ⟨_,⟨⟨p,inside,_⟩,absent⟩⟩:=((blowup y sy V v 0).and out).exists
      exact absent p inside
    · exact (A.leaf_subset_regular xr (fill.symm ▸ (show y∈{w:E3|inner ℝ w m=inner ℝ x m} \ S from ⟨hy,sy⟩))).1
  · intro y yr atHeight z yz v tv
    have yx:y∈A.leaf x:=fill.symm ▸ ⟨atHeight,yr.2⟩
    exact flat z (Relation.EqvGen.trans x y z yx yz) v tv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_nonzero_singular_double_or_flat_regular_contact_at_a_parallel_height_forces_that_entire_flat_level
