import TwoAxisHelicoid.PaperAllTrueAxialConjugatesGrowAtMostLinearlyOnTheOriginalEnd
import TwoAxisHelicoid.PaperARealLinearAxialCompanionBoundForcesTheEntireRawFoliation
import TwoAxisHelicoid.PaperTheWholeOriginalConjugateVectorHasACompactCutoffPreservingItsExactPhysicalEndLaw
import TwoAxisHelicoid.PaperOneTrueAxisForAllRawSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Under failure of conformal filling every actual blowdown, on every
shrinking sequence, foliates all of space by complete punctured parallel
planes. Its singular set is the whole true material axis. The needed
original conjugate and growth estimate are both derived internally. -/
theorem every_raw_blowdown_in_the_nonfillable_true_frame_foliates_all_space_by_full_punctured_planes
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {m:E3}(axis:m=e1 ∨ m=e3)
    (common:∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A m 0)
    :
    (∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      S=range (fun t:ℝ=>t • m) ∧ L=univ ∧ ∀c:ℝ,IsFlatBlowdownPlane A m c ∧
        ∀x:E3,inner ℝ x m=c → x≠c • m → x∈L\S ∧ A.leaf x={y:E3|inner ℝ y m=c}\{c • m} ∧
          closure (A.leaf x)={y:E3|inner ℝ y m=c}):=by
  obtain ⟨K,Y,R,ck,rc,ru,ro,law⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨B,D,_,est⟩:=no_fill_true_axial_companion_always_has_linear_growth_outside_a_fixed_ball
    s hs normal hT no horizontal vertical axis common ck Y R law
  obtain ⟨K',Z,_,_,_,cz,_,_,_,law',cap⟩:=the_entire_true_material_conjugate_has_a_locally_bounded_vector_cutoff_with_unchanged_end_differentials
    s ck Y R law
  obtain ⟨_,_,growth⟩:=cap m B D est
  intro a sh l finer S L A org blow reg hits outside
  have flat:=common a sh finer A org blow reg hits outside
  have clean:=two_axis_no_fill_every_flat_central_plane_regular_away_from_zero s hs normal hT no horizontal vertical finer sh A blow reg hits outside flat
  have conf:=raw_central_plane_regularity_confines_all_singularities_to_true_axis s horizontal vertical finer sh A
    blow reg hits outside A.closedL m axis flat clean
  obtain ⟨sing,space,_⟩:=linear_original_axial_companion_growth_forces_full_flat_raw_support s horizontal vertical finer sh A blow reg hits outside
    hs normal hT no axis flat conf K' Z R cz rc ru ro law' growth
  refine ⟨sing,space,?_⟩
  intro c
  have sc:c • m∈S:=sing ▸ ⟨c,rfl⟩
  have height:inner ℝ (c • m) m=c:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1,one_pow,mul_one]
  have fc:IsFlatBlowdownPlane A m c:=height ▸ (conf (c • m) sc).2
  refine ⟨fc,?_⟩
  intro x xc off
  obtain ⟨xr,leaf,closed,_⟩:=every_flat_level_with_one_singularity_is_one_dense_punctured_leaf finer A reg hits outside
    fc sc height (fun z sz h=>by simpa only [h] using (conf z sz).1) x xc off
  exact ⟨xr,leaf,closed⟩

/-- The original two-axis assumptions alone select a single one of the
two true axes and give the same complete singular-line foliation in all
blowdowns of any nonfillable candidate. -/
theorem nonfillable_two_axis_surface_has_one_true_singular_axis_and_the_complete_parallel_foliation_on_every_scale
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (no:letI:=T
      ¬∃U:ChartedSpace ℂ (OnePoint M),letI:=U
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    :let X:=coordinateToEuclidean ∘ s.position
     ∃m:E3,(m=e1 ∨ m=e3) ∧ originalPlaneNormalLimitAtAllScales X (N ∘ X) m ∧
    (∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      S=range (fun t:ℝ=>t • m) ∧ L=univ ∧ ∀c:ℝ,IsFlatBlowdownPlane A m c ∧
        ∀x:E3,inner ℝ x m=c → x≠c • m → x∈L\S ∧ A.leaf x={y:E3|inner ℝ y m=c}\{c • m} ∧
          closure (A.leaf x)={y:E3|inner ℝ y m=c}):=by
  intro X
  obtain ⟨m,axis,lim,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hT no horizontal vertical
  refine ⟨m,axis,lim,every_raw_blowdown_in_the_nonfillable_true_frame_foliates_all_space_by_full_punctured_planes
    s hs normal hT no horizontal vertical axis ?_⟩
  intro a sh l finer S L A org blow reg hits outside
  exact (all a sh finer A org blow reg hits outside).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_raw_blowdown_in_the_nonfillable_true_frame_foliates_all_space_by_full_punctured_planes
#print axioms TwoAxisHelicoid.Paper.nonfillable_two_axis_surface_has_one_true_singular_axis_and_the_complete_parallel_foliation_on_every_scale

