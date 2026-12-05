import TwoAxisHelicoid.PaperAtEachNonzeroSingularityOfASpecifiedUnmarkedFlatBlowdownEveryActualCompactAnnularRectangleHasAnEmbeddedOriginalSpiralWithUniformCurvatureAndNormalControlThroughItsEntireInterturnBand
import TwoAxisHelicoid.PaperEveryCompactFamilyOfPathsInARegularFlatBlowdownPlaneHasJointlyContinuousGenuineMaterialLiftsFromAllItsSmallInitialSections
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem both_prescribed_two_turn_directions_around_a_true_nonzero_flat_level_singularity_lift_from_every_low_original_material_seed_at_a_fixed_ray_with_arbitrarily_small_height_error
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
    {r:ℝ}(rp:0<r)(small:r<‖z‖)(β e:ℝ){ε:ℝ}(ep:0<ε):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection flat.1
    let J:=concentrationPlaneInclusion flat.1
    let Y:=fun x:ℝ=>z+J (r • orientationRay (x:OrientationCircle))
    ∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,∀v:ℝ,|v|<h → X i p=Y β+v • m →
      ∃F:C(unitInterval,s.carrier),F 0=p ∧ ∀t:unitInterval,
        P (X i (F t))=P z+r • orientationRay ((β+e*(2*t.val):ℝ):OrientationCircle) ∧ |inner ℝ (X i (F t)) m-c|<ε:=by
  intro X P J Y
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
  have CY:Continuous Y:=by
    have cq:Continuous (fun x:ℝ=>(x:OrientationCircle)):=by fun_prop
    exact continuous_const.add (J.continuous.comp ((orientationRay_continuous.comp cq).const_smul r))
  let θ:=fun t:unitInterval=>β+e*(2*t.val)
  let Q:C(unitInterval×PUnit.{1},E3):=⟨fun v=>Y (θ v.1),CY.comp (by dsimp [θ];fun_prop)⟩
  obtain ⟨h,hp,lift⟩:=a_compact_family_of_paths_in_a_regular_flat_blowdown_plane_lifts_jointly_from_every_continuous_family_of_sufficiently_low_original_seeds s normal finer A regular hits miss flat Q (fun t _=>⟨plane (θ t),domain (θ t)⟩) ε ep
  refine ⟨h,hp,?_⟩
  filter_upwards [lift] with i someLift
  intro p v hv eq
  obtain ⟨G,base,info⟩:=someLift (ContinuousMap.const _ p) (fun _=>v) (fun _=>⟨hv,by change X i p=Y (β+e*(2*0))+v • m;simpa only [mul_zero,add_zero] using eq⟩)
  let F:C(unitInterval,s.carrier):=⟨fun t=>G (t,PUnit.unit),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨F,base _,?_⟩
  intro t
  obtain ⟨b,bp,atHeight⟩:=(info t PUnit.unit).2
  change X i (F t)=Y (θ t)+b • m at atHeight
  refine ⟨?_,?_⟩
  · rw [atHeight]
    change P (z+J (r • orientationRay ((θ t):OrientationCircle))+b • m)=_
    rw [P.map_add,P.map_smul,(concentrationPlaneProjection_properties flat.1).2.1,smul_zero,add_zero,P.map_add,(concentrationPlaneProjection_properties flat.1).1]
  · rw [atHeight,inner_add_left,plane,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1]
    simpa only [one_pow,mul_one,add_sub_cancel_left] using bp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_prescribed_two_turn_directions_around_a_true_nonzero_flat_level_singularity_lift_from_every_low_original_material_seed_at_a_fixed_ray_with_arbitrarily_small_height_error
