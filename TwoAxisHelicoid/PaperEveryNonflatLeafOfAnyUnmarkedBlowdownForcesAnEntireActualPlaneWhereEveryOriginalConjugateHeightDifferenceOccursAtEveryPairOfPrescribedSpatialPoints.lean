import TwoAxisHelicoid.PaperAnyUnboundedAboveNonflatLeafOfAnUnmarkedOriginalBlowdownRealizesEveryRealMaterialCompanionDifferenceAtEveryPairOfPointsOfItsHighestActualPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- With no height bound and no marked original axis, every genuine
nonflat leaf forces a full actual plane on which all unreferenced
original end-companion differences occur at every ordered point pair. -/
theorem every_nonflat_leaf_of_an_arbitrary_original_blowdown_has_a_genuine_flat_plane_on_which_every_prescribed_material_companion_height_difference_is_attained_at_every_pair_of_spatial_points
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖):
    ∃c:ℝ,IsFlatBlowdownPlane A n c ∧ ∀x:E3,inner ℝ x n=c → ∀z:E3,inner ℝ z n=c → ∀t:ℝ,
      ∃p b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 x) ∧
        Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 z) ∧
        Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) n) (l:Filter ℕ) (𝓝 t):=by
  by_cases upper:∀T:ℝ,∃z∈A.leaf y,T< inner ℝ z n
  · obtain ⟨c,_,_,fc,_,pairs⟩:=every_original_companion_difference_is_attained_at_every_prescribed_pair_of_spatial_points_on_the_finite_face_of_an_unbounded_above_nonflat_leaf s finer sh A blow regular hits outside central yr gap upper K Y R ck rc ru ro companion
    exact ⟨c,fc,pairs⟩
  by_cases lower:∀T:ℝ,∃z∈A.leaf y,T< inner ℝ z (-n)
  · have fc₀:IsFlatBlowdownPlane A (-n) 0:=by simpa only [neg_zero] using reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr central
    have missing:¬IsFlatBlowdownPlane A (-n) (inner ℝ y (-n)):=by rwa [inner_neg_right,reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane]
    obtain ⟨c,_,_,fc,_,pairs⟩:=every_original_companion_difference_is_attained_at_every_prescribed_pair_of_spatial_points_on_the_finite_face_of_an_unbounded_above_nonflat_leaf s finer sh A blow regular hits outside fc₀ yr missing lower K Y R ck rc ru ro companion
    refine ⟨-c,?_,?_⟩
    · exact reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mp (by simpa only [neg_neg] using fc)
    · intro x hx z hz t
      obtain ⟨p,b,cp,cb,cv⟩:=pairs x (by rw [inner_neg_right,hx,neg_neg]) z (by rw [inner_neg_right,hz,neg_neg]) (-t)
      exact ⟨p,b,cp,cb,by simpa only [inner_neg_right,neg_neg] using cv.neg⟩
  push Not at upper lower
  obtain ⟨b,ub⟩:=upper
  obtain ⟨e,lb⟩:=lower
  have bounded:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H:=by
    refine ⟨max b e,?_⟩
    intro z hz
    have l:=lb z hz
    rw [inner_neg_right] at l
    exact abs_le.mpr ⟨by linarith [le_max_right b e],(ub z hz).trans (le_max_left b e)⟩
  obtain ⟨u,_,_,_,fc,_,_,_,pairs⟩:=every_real_original_companion_height_difference_is_realized_at_every_prescribed_pair_of_points_of_either_two_faces_of_any_bounded_nonflat_leaf s finer sh A blow regular hits outside central yr gap bounded K Y R ck rc ru ro companion
  exact ⟨_,fc,fun x hx z hz t=>pairs x (Or.inl hx) z (Or.inl hz) t⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_nonflat_leaf_of_an_arbitrary_original_blowdown_has_a_genuine_flat_plane_on_which_every_prescribed_material_companion_height_difference_is_attained_at_every_pair_of_spatial_points
