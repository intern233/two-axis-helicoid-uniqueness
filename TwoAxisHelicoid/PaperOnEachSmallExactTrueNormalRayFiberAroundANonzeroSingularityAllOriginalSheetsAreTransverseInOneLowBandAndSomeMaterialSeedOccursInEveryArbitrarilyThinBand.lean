import TwoAxisHelicoid.PaperEveryPrescribedPolarRayBaseCanBeShiftedToAnyOtherRayWithinOneForwardOrReverseTrueTurnWithAnExactIdentityAtAllLaterParameters
import TwoAxisHelicoid.PaperAtEachNonzeroSingularityOfASpecifiedUnmarkedFlatBlowdownEveryActualCompactAnnularRectangleHasAnEmbeddedOriginalSpiralWithUniformCurvatureAndNormalControlThroughItsEntireInterturnBand
import TwoAxisHelicoid.PaperEveryCompactFamilyOfPathsInARegularFlatBlowdownPlaneHasJointlyContinuousGenuineMaterialLiftsFromAllItsSmallInitialSections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem at_each_fixed_small_ray_of_a_genuine_nonzero_singularity_the_exact_original_normal_fiber_has_one_transverse_window_and_has_material_seeds_eventually_in_every_smaller_height_interval
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(_nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
    {r:ℝ}(rp:0<r)(small:r<‖z‖)(β:ℝ):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let J:=concentrationPlaneInclusion flat.1
    let Y:=fun x:ℝ=>z+J (r • orientationRay (x:OrientationCircle))
    (∃δ>0,∀ᶠ i in (l:Filter ℕ),∀v:ℝ,|v|<δ → ∀p:s.carrier,X i p=Y β+v • m → inner ℝ m (N (coordinateToEuclidean (s.position p)))≠0) ∧
    ∀h>0,∀ᶠ i in (l:Filter ℕ),∃(p:s.carrier)(v:ℝ),|v|<h ∧ X i p=Y β+v • m:=by
  intro X J Y
  have plane(x:ℝ):inner ℝ (Y x) m=c:=by
    have zero:inner ℝ (J (r • orientationRay (x:OrientationCircle))) m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates flat.1) _).property
    exact (inner_add_left _ _ _).trans (by rw [zero,add_zero,level])
  have domain(x:ℝ):Y x∉S:=by
    intro sy
    have sep:dist (Y x) z=r:=by
      rw [dist_eq_norm,show Y x-z=J (r • orientationRay (x:OrientationCircle)) by simp [Y],(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,Real.norm_of_nonneg rp.le,orientationRay_norm,mul_one]
    have ne:z≠Y x:=(dist_pos.mp (sep.trans_gt rp)).symm
    have seg:=distinct_singularities_in_one_genuine_flat_level_of_any_original_surface_have_the_origin_on_the_segment_between_them s finer shr A sing regular hits miss flat zs sy level (plane x) ne
    have incl:segment ℝ z (Y x)⊆closedBall z r:=(convex_closedBall z _).segment_subset (mem_closedBall_self rp.le) (mem_closedBall.mpr sep.le)
    have bnd:=mem_closedBall.mp (incl seg)
    rw [dist_zero_left] at bnd
    exact small.not_ge bnd
  obtain ⟨δ,dp,trans⟩:=the_original_normal_is_transverse_throughout_a_uniform_band_over_any_compact_regular_flat_set s normal finer A regular hits miss flat (K:={Y β}) (isCompact_singleton) (by rintro x hx;rw [Set.mem_singleton_iff] at hx;rw [hx];exact ⟨plane β,domain β⟩)
  refine ⟨⟨δ,dp,trans.mono (fun _ f v hv p eq=>f _ (mem_singleton _) _ hv _ eq.symm)⟩,?_⟩
  intro h hp
  obtain ⟨τ,tp,material⟩:=every_nonzero_singularity_in_one_true_flat_level_supports_an_embedded_original_polar_spiral_with_small_curvature_and_nearly_polar_normals_on_its_entire_material_band s normal finer shr A sing regular hits miss zs _nz (level ▸ flat) (lo:=r) (hi:=r) rp le_rfl small (β+|β|+2) hp
  obtain ⟨k,kr,sray⟩:=(every_two_real_polar_starting_rays_differ_by_less_than_one_full_turn_in_either_chosen_direction_with_the_same_identity_persisting_at_every_real_parameter 0 β 1 (Or.inl rfl)).1
  let u:ℝ×ℝ:=(r,k)
  have ku: k≤β+|β|+2:=by linarith only [neg_abs_le β,kr.2]
  have uD:u∈Set.Icc r r ×ˢ Set.Icc 0 (β+|β|+2):=⟨⟨le_rfl,le_rfl⟩,kr.1,ku⟩
  have matchRay:orientationRay (k:OrientationCircle)=orientationRay (β:OrientationCircle):=by simpa using sray 0
  filter_upwards [material] with i ⟨G,_,data,_,_⟩
  obtain ⟨thin,_,eq⟩:=data u uD
  refine ⟨G u,inner ℝ (X i (G u)-z) m,thin.trans_le (min_le_right _ _),?_⟩
  change X i (G u)=z+J (r • orientationRay (k:OrientationCircle))+inner ℝ (X i (G u)-z) m • m at eq
  rwa [matchRay] at eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_each_fixed_small_ray_of_a_genuine_nonzero_singularity_the_exact_original_normal_fiber_has_one_transverse_window_and_has_material_seeds_eventually_in_every_smaller_height_interval
