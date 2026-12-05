import TwoAxisHelicoid.PaperAnIsolatedCoreBlowdownAlwaysHasAWholeOpenHalfspaceWithoutAnyGenuineFlatPlaneAndCoreMaterialReachingThatSide
import TwoAxisHelicoid.PaperAnyUnboundedAboveNonflatLeafOfAnUnmarkedOriginalBlowdownRealizesEveryRealMaterialCompanionDifferenceAtEveryPairOfPointsOfItsHighestActualPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Both positions and the signed scalar companion difference can be
prescribed independently on the central plane of each isolated-core
blowdown. The companion and the original blowdown are fixed in advance. -/
theorem every_isolated_core_blowdown_of_an_unmarked_original_surface_has_all_prescribed_actual_companion_differences_at_every_pair_of_points_of_its_central_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (isolated:∀z∈S,z=0){m:E3}(fc:IsFlatBlowdownPlane A m 0)
    (K:Set s.carrier) (Y R:s.carrier→RawSpatialCoordinates) (ck:IsCompact K)
    (rc:Continuous (coordinateToEuclidean ∘ R)) (ru:∀ q,‖coordinateToEuclidean (R q)‖=1)
    (ro:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0)
    (companion:∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖):
    ∃n:E3,IsFlatBlowdownPlane A n 0 ∧ ∀x:E3,inner ℝ x n=0 → ∀z:E3,inner ℝ z n=0 → ∀t:ℝ,
      ∃p b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 x) ∧
        Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 z) ∧
        Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) n) (l:Filter ℕ) (𝓝 t):=by
  obtain ⟨u,ur,_⟩:=fc.2.2.1
  obtain ⟨_,base,_⟩:=(hits u ur.1 univ Filter.univ_mem).exists
  obtain ⟨n,_,central,noPlane,y,yr,_,yp,_⟩:=every_isolated_original_blowdown_has_an_orientation_with_no_positive_flat_height_and_a_positive_actual_core_limit s finer sh A blow regular hits outside base isolated fc
  have gap:=noPlane _ yp
  have pos:∀z∈A.leaf y,0< inner ℝ z n:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s finer sh A blow regular hits outside central yr yp.ne' with good|op
    · exact good
    · exact (yp.not_gt (op _ (A.mem_leaf_self y))).elim
  have upper:∀T:ℝ,∃z∈A.leaf y,T< inner ℝ z n:=by
    by_contra bad
    push Not at bad
    obtain ⟨b,ub⟩:=bad
    have bd:∃b:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤b:=⟨b,fun z h=>by rw [abs_of_pos (pos z h)];exact ub z h⟩
    obtain ⟨_,_,v,_,_,fv,mid,_⟩:=every_real_original_companion_height_difference_is_realized_at_every_prescribed_pair_of_points_of_either_two_faces_of_any_bounded_nonflat_leaf s finer sh A blow regular hits outside central yr gap bd K Y R ck rc ru ro companion
    exact noPlane _ (yp.trans mid.2) fv
  obtain ⟨c,cp,_,flat,_,pairs⟩:=every_original_companion_difference_is_attained_at_every_prescribed_pair_of_spatial_points_on_the_finite_face_of_an_unbounded_above_nonflat_leaf s finer sh A blow regular hits outside central yr gap upper K Y R ck rc ru ro companion
  have zero:c=0:=le_antisymm (le_of_not_gt (fun h=>noPlane c h flat)) cp
  exact ⟨n,central,zero ▸ pairs⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_isolated_core_blowdown_of_an_unmarked_original_surface_has_all_prescribed_actual_companion_differences_at_every_pair_of_points_of_its_central_plane
