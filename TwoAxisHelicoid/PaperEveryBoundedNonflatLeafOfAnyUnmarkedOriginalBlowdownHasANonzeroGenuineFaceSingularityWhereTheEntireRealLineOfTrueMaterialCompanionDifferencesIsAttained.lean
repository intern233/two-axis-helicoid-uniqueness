import TwoAxisHelicoid.PaperEveryRealOriginalCompanionHeightDifferenceIsAttainedAtAnyTwoPrescribedSpatialPointsOnEitherPairOfFacesOfAnUnmarkedBoundedGap
import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- With no prescribed companion, a single bounded nonflat leaf gives
a noncentral genuine curvature singularity on an actual face plane.
The raw original end has an exact isometric conormal primitive whose
scalar differences realize every real value at that one spatial point. -/
theorem a_bounded_nonflat_leaf_of_any_original_blowdown_forces_every_real_coincident_point_companion_difference_at_one_nonzero_face_singularity
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n y:E3}(central:IsFlatBlowdownPlane A n 0)(yr:y∈L \ S)(gap:¬IsFlatBlowdownPlane A n (inner ℝ y n))
    (bound:∃H:ℝ,∀z∈A.leaf y,|inner ℝ z n|≤H):
    ∃x∈S,inner ℝ x n≠0 ∧ x≠0 ∧ IsFlatBlowdownPlane A n (inner ℝ x n) ∧
      ∃(K:Set s.carrier)(Y R:s.carrier→RawSpatialCoordinates),IsCompact K ∧
        Continuous (coordinateToEuclidean ∘ R) ∧ (∀q,‖coordinateToEuclidean (R q)‖=1) ∧
        (∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (coordinateToEuclidean (R q))=0) ∧
        (∀(p:ℂ→s.carrier)(u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
          DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
          ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖) ∧
        ∀t:ℝ,∃p b:ℕ→s.carrier,Tendsto (fun j=>a j • coordinateToEuclidean (s.position (p j))) (l:Filter ℕ) (𝓝 x) ∧
          Tendsto (fun j=>a j • coordinateToEuclidean (s.position (b j))) (l:Filter ℕ) (𝓝 x) ∧
          Tendsto (fun j=>inner ℝ (a j • coordinateToEuclidean (Y (p j))-a j • coordinateToEuclidean (Y (b j))) n) (l:Filter ℕ) (𝓝 t):=by
  obtain ⟨K,Y,R,ck,rc,ru,ro,companion⟩:=s.raw_end_physical_conjugate_and_spatial_normal
  obtain ⟨u,su,v,sv,fu,fv,mid,_,pairs⟩:=every_real_original_companion_height_difference_is_realized_at_every_prescribed_pair_of_points_of_either_two_faces_of_any_bounded_nonflat_leaf
    s finer sh A blow regular hits outside central yr gap bound K Y R ck rc ru ro companion
  by_cases un:inner ℝ u n=0
  · have vn:inner ℝ v n≠0:=((un ▸ mid.1).trans mid.2).ne'
    exact ⟨v,sv,vn,fun e=>vn (by rw [e,inner_zero_left]),fv,K,Y,R,ck,rc,ru,ro,companion,pairs v (Or.inr rfl) v (Or.inr rfl)⟩
  · exact ⟨u,su,un,fun e=>un (by rw [e,inner_zero_left]),fu,K,Y,R,ck,rc,ru,ro,companion,pairs u (Or.inl rfl) u (Or.inl rfl)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_bounded_nonflat_leaf_of_any_original_blowdown_forces_every_real_coincident_point_companion_difference_at_one_nonzero_face_singularity
