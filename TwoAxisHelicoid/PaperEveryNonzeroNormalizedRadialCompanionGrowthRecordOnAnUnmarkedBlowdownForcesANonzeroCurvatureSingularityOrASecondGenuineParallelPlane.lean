import TwoAxisHelicoid.PaperEveryUnmarkedMinimalPuncturedTorusHasAGenuinelyCurvedMaterialPointAndTheOriginIsSingularOnEveryShrinkingBlowdown
import TwoAxisHelicoid.PaperEveryNonemptyTrueCurvatureSetContainsTheCoreAndEveryGenuineFlatPlaneIsTheClosureOfItsSingleRegularLeaf
import TwoAxisHelicoid.PaperEveryFlatPlaneBeyondAnyOneSidedNonzeroSingularEndpointOfAnyOriginalBlowdownForcesAnotherGenuineSingularity
import TwoAxisHelicoid.PaperEveryLeafAboveAHighestCentralFlatPlaneOfAnyUnmarkedBlowdownIsProperSimplyConnectedAndAccumulatesOnTheEntirePlane
import TwoAxisHelicoid.PaperClippedConjugateRecordsSaturateEveryOriginalRegularLeafClosure
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- If the central plane is the only genuine parallel plane, the
closure of every regular leaf contains the collapsed core. -/
theorem every_regular_leaf_of_an_unmarked_blowdown_with_only_the_central_parallel_plane_has_the_core_in_its_closure
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(central:IsFlatBlowdownPlane A n 0)(onlyPlane:∀c:ℝ,IsFlatBlowdownPlane A n c → c=0)
    {x:E3}(xr:x∈L \ S): (0:E3)∈closure (A.leaf x):=by
  have side(m:E3)(f:IsFlatBlowdownPlane A m 0)(top:∀c>0,¬IsFlatBlowdownPlane A m c)(pos:0< inner ℝ x m): (0:E3)∈closure (A.leaf x):=by
    obtain ⟨_,_,ext,_,_⟩:=each_leaf_above_a_highest_central_flat_plane_of_an_unmarked_original_blowdown_is_simply_connected_proper_and_meets_every_positive_height s finer sh A blow regular hits outside f top xr.1 pos
    exact ext (by simp)
  rcases lt_trichotomy (inner ℝ x n) 0 with neg|zero|pos
  · have f:IsFlatBlowdownPlane A (-n) 0:=by simpa only [neg_zero] using reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mpr central
    apply side (-n) f _ (by rw [inner_neg_right];exact neg_pos.mpr neg)
    intro c cp fc
    have fn:IsFlatBlowdownPlane A n (-c):=reversing_the_unit_normal_and_height_keeps_the_same_actual_blowdown_plane.mp (by simpa only [neg_neg] using fc)
    exact cp.ne' (neg_eq_zero.mp (onlyPlane _ fn))
  · rw [(every_genuine_flat_level_of_any_unmarked_original_blowdown_is_the_closure_of_one_regular_punctured_plane s finer sh A blow regular hits outside central xr zero).2]
    simp
  · exact side n central (fun c hp fc=>hp.ne' (onlyPlane c fc)) pos

/-- A marked radial growth record cannot survive on any unmarked
blowdown whose entire singular set and whose only flat level are both
central. Its scalar mark propagates to the origin where the radial
record bound forces its value to vanish. -/
theorem a_unit_radial_record_of_any_faster_rescaled_original_end_conjugate_forces_an_off_origin_singularity_or_a_second_parallel_true_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}(central:IsFlatBlowdownPlane A n 0)
    {K:Set s.carrier}(ck:IsCompact K)(Y R:s.carrier→RawSpatialCoordinates)
    (law:∀ (p:ℂ→s.carrier)(u:ℂ),p u∉K → DifferentiableAt ℝ (s.position ∘ p) u →
      DifferentiableAt ℝ (Y ∘ p) u ∧ ∀v:ℂ,fderiv ℝ (Y ∘ p) u v= -(R (p u) ⨯₃ fderiv ℝ (s.position ∘ p) u v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) u v)‖=‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) u v)‖)
    (m:E3)(F:s.carrier→ℝ){D:ℝ}(eq:∀p,D≤‖coordinateToEuclidean (s.position p)‖ → F p=inner ℝ m (coordinateToEuclidean (Y p)))
    {b:ℕ→ℝ}(fast:Tendsto b (l:Filter ℕ) (𝓝 0))
    (innerBound:∀i p,‖a i • coordinateToEuclidean (s.position p)‖≤1 →
      |b i*(a i*F p)|≤2*(a i+‖a i • coordinateToEuclidean (s.position p)‖))
    {x:E3}(q:ℕ→s.carrier)(cv:Tendsto (fun i=>a i • coordinateToEuclidean (s.position (q i))) (l:Filter ℕ) (𝓝 x))
    (mark:Tendsto (fun i=>b i*(a i*F (q i))) (l:Filter ℕ) (𝓝 1)):
    (∃z∈S,z≠0) ∨ ∃c:ℝ,c≠0 ∧ IsFlatBlowdownPlane A n c:=by
  by_contra! no
  obtain ⟨core,levels⟩:=no
  have onlyPlane(c:ℝ)(fc:IsFlatBlowdownPlane A n c):c=0:=by_contra fun ne=>levels c ne fc
  have origin:=the_origin_is_a_curvature_singularity_of_every_actual_shrinking_blowdown_of_every_unmarked_original_minimal_punctured_torus s A.positive sh regular
  have supp:x∈L:=by
    by_contra miss
    obtain ⟨U,near,none⟩:=outside x miss
    obtain ⟨i,hit,avoid⟩:=((cv.eventually near).and (finer none)).exists
    exact avoid (q i) hit
  have atCore:∃p:ℕ→s.carrier,Tendsto (fun i=>a i • coordinateToEuclidean (s.position (p i))) (l:Filter ℕ) (𝓝 (0:E3)) ∧
      Tendsto (fun i=>b i*(a i*F (p i))) (l:Filter ℕ) (𝓝 1):=by
    by_cases xs:x∈S
    · exact ⟨q,(core x xs) ▸ cv,mark⟩
    · have xr:x∈L \ S:=⟨supp,xs⟩
      exact all_clipped_faster_original_companion_labels_saturate_every_regular_leaf_closure s finer (sh.mono_left finer) fast A origin regular hits outside ck Y R law m F eq xr 1 ⟨q,cv,mark⟩ 0
        (every_regular_leaf_of_an_unmarked_blowdown_with_only_the_central_parallel_plane_has_the_core_in_its_closure s finer sh A blow regular hits outside central onlyPlane xr)
  obtain ⟨p,cp,one⟩:=atCore
  have normZ:Tendsto (fun i=>‖a i • coordinateToEuclidean (s.position (p i))‖) (l:Filter ℕ) (𝓝 0):=by simpa only [norm_zero] using cp.norm
  have vanish:Tendsto (fun i=>b i*(a i*F (p i))) (l:Filter ℕ) (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun i=>2*(a i+‖a i • coordinateToEuclidean (s.position (p i))‖)) (l:Filter ℕ) (𝓝 0) from by simpa only [zero_add,mul_zero] using ((sh.mono_left finer).add normZ).const_mul 2)
    filter_upwards [normZ.eventually_lt_const zero_lt_one] with i small
    exact innerBound i (p i) small.le
  exact one_ne_zero (tendsto_nhds_unique one vanish)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_leaf_of_an_unmarked_blowdown_with_only_the_central_parallel_plane_has_the_core_in_its_closure
#print axioms TwoAxisHelicoid.Paper.a_unit_radial_record_of_any_faster_rescaled_original_end_conjugate_forces_an_off_origin_singularity_or_a_second_parallel_true_plane
