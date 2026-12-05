import TwoAxisHelicoid.PaperBothBoundaryPlanesOfEveryBoundedNonflatLeafOfAnArbitraryOriginalBlowdownContainGenuineCurvatureSingularities

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}
    {A:BlowdownRegularAtlas s a l S L}{n:E3}{c:ℝ}:
    IsFlatBlowdownPlane A (-n) (-c) ↔ IsFlatBlowdownPlane A n c := by
  simp only [IsFlatBlowdownPlane,norm_neg,inner_neg_right,neg_inj,neg_eq_zero]

/-- Every prescribed genuine central normal detects a genuine singularity on
each boundary plane of every nonflat bounded-height actual leaf. -/
theorem each_prescribed_central_normal_detects_actual_curvature_singularities_on_both_faces_of_every_bounded_nonflat_leaf
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(flat:IsFlatBlowdownPlane A n 0){y:E3}(yr:y∈L \ S)
    (gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))(bound:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H):
    ∃u∈S,∃v∈S,IsFlatBlowdownPlane A n (inner ℝ u n) ∧ IsFlatBlowdownPlane A n (inner ℝ v n) ∧
      (∀z∈A.leaf y,inner ℝ u n< inner ℝ z n ∧ inner ℝ z n< inner ℝ v n) ∧
      ∀c∈Ioo (inner ℝ u n) (inner ℝ v n),¬IsFlatBlowdownPlane A n c := by
  obtain ⟨m,fm,caps⟩:=both_boundary_planes_of_every_bounded_height_nonflat_leaf_of_an_arbitrary_unmarked_original_blowdown_contain_genuine_curvature_singularities
    s finer sh A blow regular hits outside
  rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh finer A blow regular hits outside fm flat with same|rev
  · rw [same] at caps;exact caps y yr gap bound
  rw [rev] at caps
  have gap':¬IsFlatBlowdownPlane A (-n) (inner ℝ y (-n)):=by rwa [inner_neg_right,reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane]
  obtain ⟨u,su,v,sv,fu,fv,inside,none⟩:=caps y yr gap' (by simpa only [inner_neg_right,abs_neg] using bound)
  simp only [inner_neg_right,reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane,neg_lt_neg_iff] at fu fv inside
  refine ⟨v,sv,u,su,fv,fu,fun z hz=>⟨(inside z hz).2,(inside z hz).1⟩,?_⟩
  intro c hc fc
  apply none (-c) _ (reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr fc)
  simpa only [inner_neg_right,mem_Ioo,neg_lt_neg_iff] using (show c< inner ℝ u n ∧ inner ℝ v n<c from ⟨hc.2,hc.1⟩)

/-- A locally uppermost singular point away from the collapsed core cannot
be followed by a genuine flat plane without another true singularity at
a strictly higher height no greater than that plane. Both signs are allowed. -/
theorem a_genuine_flat_plane_above_a_one_sided_nonzero_singular_endpoint_forces_a_second_genuine_singularity_no_higher_than_that_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n o:E3}(central:IsFlatBlowdownPlane A n 0)(so:o∈S)(nz:o≠0)
    {r:ℝ}(rp:0<r)(terminal:∀w∈S,dist w o<r → inner ℝ w n≤ inner ℝ o n)
    {c:ℝ}(higher:inner ℝ o n<c)(fc:IsFlatBlowdownPlane A n c):
    ∃v∈S,inner ℝ o n< inner ℝ v n ∧ inner ℝ v n≤c := by
  obtain ⟨N,nc,unit,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have fo:=a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s finer sh A blow regular hits outside A.closedL central o so nz
  obtain ⟨δ,dp,nearby⟩:=a_one_sided_singular_endpoint_of_any_original_blowdown_forces_a_nonempty_open_slab_of_regular_single_sheets_with_material_at_every_intermediate_height
    s finer sh A blow regular hits outside nc unit orth so nz fo rp terminal zero_lt_one
  let t:=inner ℝ o n+min δ (c-inner ℝ o n)/2
  have inc:0< min δ (c-inner ℝ o n):=lt_min dp (sub_pos.mpr higher)
  have lo:inner ℝ o n<t:=by dsimp [t];linarith
  have hi:t<c:=by dsimp [t];linarith [min_le_right δ (c-inner ℝ o n)]
  have tδ:t< inner ℝ o n+δ:=by dsimp [t];linarith [min_le_left δ (c-inner ℝ o n)]
  obtain ⟨gap,_,_,y,yr,_,yt⟩:=nearby t ⟨lo,tδ⟩
  have lside:∀z∈A.leaf y,inner ℝ o n< inner ℝ z n:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fo yr (yt ▸ lo.ne')).resolve_right
    (fun no=>lo.not_ge (yt ▸ (no y (A.mem_leaf_self _)).le))
  have hside:∀z∈A.leaf y,inner ℝ z n<c:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside fc yr (yt ▸ hi.ne)).resolve_left
    (fun no=>hi.not_ge (yt ▸ (no y (A.mem_leaf_self _)).le))
  have bound:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H:=by
    refine ⟨|inner ℝ o n|+|c|,?_⟩
    intro z hz
    exact abs_le.mpr ⟨by linarith [(lside z hz),neg_abs_le (inner ℝ o n),abs_nonneg c],by linarith [(hside z hz),le_abs_self c,abs_nonneg (inner ℝ o n)]⟩
  obtain ⟨u,_,v,sv,_,_,between,empty⟩:=each_prescribed_central_normal_detects_actual_curvature_singularities_on_both_faces_of_every_bounded_nonflat_leaf
    s finer sh A blow regular hits outside central yr (yt ▸ gap) bound
  have yrange:=between y (A.mem_leaf_self _)
  rw [yt] at yrange
  exact ⟨v,sv,lo.trans yrange.2,le_of_not_gt (fun bad=>empty c ⟨yrange.1.trans hi,bad⟩ fc)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane
#print axioms TwoAxisHelicoid.Paper.each_prescribed_central_normal_detects_actual_curvature_singularities_on_both_faces_of_every_bounded_nonflat_leaf
#print axioms TwoAxisHelicoid.Paper.a_genuine_flat_plane_above_a_one_sided_nonzero_singular_endpoint_forces_a_second_genuine_singularity_no_higher_than_that_plane
