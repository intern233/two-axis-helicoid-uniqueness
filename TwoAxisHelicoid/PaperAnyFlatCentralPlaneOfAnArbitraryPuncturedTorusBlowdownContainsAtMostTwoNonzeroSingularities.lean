import TwoAxisHelicoid.PaperEachNoncentralFlatLevelOfAnArbitraryOriginalBlowdownContainsAtMostOneGenuineCurvatureSingularity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

private theorem negative_inner_of_zero_on_nonzero_chord {u v:E3}(un:u≠0)(vn:v≠0)
    (hit:(0:E3)∈segment ℝ u v):inner ℝ v u<0 := by
  obtain ⟨a,b,ha,hb,ab,eq⟩:=hit
  have ap:0<a:=by
    by_contra! na
    have az:a=0:=le_antisymm na ha
    have bo:b=1:=by linarith only [az,ab]
    exact vn (by simpa only [az,bo,zero_smul,one_smul,zero_add] using eq)
  have identity:=congrArg (fun w:E3=>inner ℝ w u) eq
  change inner ℝ (a • u+b • v) u=inner ℝ 0 u at identity
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,inner_zero_left] at identity
  by_contra! nonneg
  have pos:=mul_pos ap (sq_pos_of_pos (norm_pos_iff.mpr un))
  linarith only [pos,mul_nonneg hb nonneg,identity]

/-- Every central flat level has at most two nonzero singularities. If both
are present, the collapsed core is strictly between them. -/
theorem every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(flat:IsFlatBlowdownPlane A n 0):
    ∃u v:E3,∀w∈S,inner ℝ w n=0 → w=0 ∨ w=u ∨ w=v := by
  let K:=S∩{w:E3|inner ℝ w n=0}
  have chord {u v:E3}(pu:u∈K)(pv:v∈K)(ne:u≠v):(0:E3)∈segment ℝ u v :=
    distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them
      s finer sh A blow regular hits outside flat pu.1 pv.1 pu.2 pv.2 ne
  by_cases one:∃u∈K,u≠0
  · obtain ⟨u,uk,un⟩:=one
    by_cases two:∃v∈K,v≠0 ∧ v≠u
    · obtain ⟨v,vk,vn,vu⟩:=two
      refine ⟨u,v,?_⟩
      intro w sw level
      have wk:w∈K:=⟨sw,level⟩
      by_contra! rest
      obtain ⟨wn,wu,wv⟩:=rest
      have a:=negative_inner_of_zero_on_nonzero_chord un vn (chord uk vk vu.symm)
      have b:=negative_inner_of_zero_on_nonzero_chord un wn (chord uk wk wu.symm)
      have d:=chord vk wk wv.symm
      let F:=innerSL ℝ u
      have cv:Convex ℝ ((F:E3→ℝ) ⁻¹' Iio 0):=(convex_Iio (0:ℝ)).linear_preimage F.toLinearMap
      have neg:F 0<0:=cv.segment_subset (show v∈(F:E3→ℝ) ⁻¹' Iio 0 by change inner ℝ u v<0;rwa [real_inner_comm])
        (show w∈(F:E3→ℝ) ⁻¹' Iio 0 by change inner ℝ u w<0;rwa [real_inner_comm]) d
      simp at neg
    · refine ⟨u,u,?_⟩
      intro w sw level
      by_contra! all
      exact two ⟨w,⟨sw,level⟩,all.1,all.2.1⟩
  · refine ⟨0,0,?_⟩
    intro w sw level
    exact Or.inl (by_contra fun wn=>one ⟨w,⟨sw,level⟩,wn⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities
