import TwoAxisHelicoid.PaperEveryActualLowMaterialSeedOnAnyPrescribedRayOfEverySmallCircleAboutASpecifiedNonzeroSingularityHasTheSamePositiveOneTurnRankAndALengthControlledReturnInAnyPrescribedThinSlab
import TwoAxisHelicoid.PaperEveryPositiveActualOneTurnWithTransverseNormalsThroughoutTheTrackAndAllInterveningOriginalBaseFiberSheetsHasOddCompleteMaterialReturnRank
import TwoAxisHelicoid.PaperOnEachSmallExactTrueNormalRayFiberAroundANonzeroSingularityAllOriginalSheetsAreTransverseInOneLowBandAndSomeMaterialSeedOccursInEveryArbitrarilyThinBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem the_common_arbitrarily_thin_uniform_material_one_turn_from_every_seed_and_ray_at_each_small_radius_has_an_odd_complete_open_fiber_rank_and_an_even_consecutive_sheet_displacement
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection flat.1
    let J:=concentrationPlaneInclusion flat.1
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun i (p q:s.carrier)=>{h:ℝ|h∈Ioo (inner ℝ (X i p) m) (inner ℝ (X i q) m) ∧ π (X i p)+h • m∈range (X i)}
    ∃rMax M:ℝ,0<rMax ∧ 0<M ∧ ∀r∈Ioc (0:ℝ) rMax,
      ∃(e:ℝ)(j:ℕ),(e=1 ∨ e= -1) ∧ (j:ℝ)≤M ∧ Odd j ∧ ∀β:ℝ,∀ε>0,∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,∀v:ℝ,|v|<h →
        X i p=z+J (r • orientationRay (β:OrientationCircle))+v • m →
        ∃b:C(unitInterval,s.carrier),b 0=p ∧ (∀t:unitInterval,
          P (X i (b t))=P z+r • orientationRay ((β+e*t.val:ℝ):OrientationCircle) ∧
          |inner ℝ (X i (b t)) m-c|<ε ∧ 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (b t))))|) ∧
          inner ℝ (X i p) m < inner ℝ (X i (b 1)) m ∧ (E i p (b 1)).Finite ∧ Nat.card (E i p (b 1))=j ∧
          (∀u t:unitInterval,dist (X i (b u)) (X i (b t))≤(8*Real.pi*r)*dist u t) ∧
          eVariationOn (fun t=>X i (b t)) univ≤ENNReal.ofReal (8*Real.pi*r):=by
  intro X P J π E
  obtain ⟨R,M,rp,mp,base⟩:=all_actual_low_physical_seeds_at_any_prescribed_ray_of_every_sufficiently_small_round_circle_about_a_nonzero_singularity_return_in_an_arbitrarily_thin_slab_with_identical_positive_bounded_rank_and_length_at_most_eight_pi_r s normal finer shr A sing regular hits miss nz zs level flat
  have zn:=norm_pos_iff.mpr nz
  refine ⟨min R (‖z‖/2),M,lt_min rp (half_pos zn),mp,?_⟩
  intro r rr
  have rad:=rr.1
  have bound:r≤R:=rr.2.trans (min_le_left _ _)
  have small:r<‖z‖:=(rr.2.trans (min_le_right _ _)).trans_lt (half_lt_self zn)
  obtain ⟨e,j,sign,num,law⟩:=base r ⟨rad,bound⟩
  refine ⟨e,j,sign,num,?_,law⟩
  obtain ⟨⟨δ,dp,across⟩,seeds⟩:=at_each_fixed_small_ray_of_a_genuine_nonzero_singularity_the_exact_original_normal_fiber_has_one_transverse_window_and_has_material_seeds_eventually_in_every_smaller_height_interval s normal finer shr A sing regular hits miss nz zs level flat rad small 0
  obtain ⟨h,hp,turn⟩:=law 0 (δ/2) (half_pos dp)
  obtain ⟨i,trans,⟨p,v,near,pos⟩,all⟩:=(across.and ((seeds h hp).and turn)).exists
  obtain ⟨b,first,path,up,fi,card,_,_⟩:=all p v near pos
  let H:=fun p:s.carrier=>inner ℝ (X i p) m
  let o:=z+J (r • orientationRay ((0:ℝ):OrientationCircle))
  have levelO:inner ℝ o m=c:=by
    have zero:inner ℝ (J (r • orientationRay ((0:ℝ):OrientationCircle))) m=0:=(normalReferencePlane_mem m _).mp ((normalReferencePlaneCoordinates flat.1) _).property
    change inner ℝ (z+_) m=c;rw [inner_add_left,level,zero,add_zero]
  have hit:X i (b 0)=o+v • m:=by rw [first];exact pos
  have h0:H (b 0)=c+v:=by
    change inner ℝ (X i (b 0)) m=_
    rw [hit,inner_add_left,levelO,real_inner_smul_left,real_inner_self_eq_norm_sq,flat.1]
    ring
  have equal(w:ℝ):π (X i (b 0))+w • m=o+(w-c) • m:=by
    change X i (b 0)-H (b 0) • m+w • m=_
    rw [hit,h0];module
  have loop:P (X i (b 1))=P (X i (b 0)):=by
    rw [(path 1).1,(path 0).1]
    have z:=(every_two_real_polar_starting_rays_differ_by_less_than_one_full_turn_in_either_chosen_direction_with_the_same_identity_persisting_at_every_real_parameter 0 0 e sign).2 0
    change P _+r • orientationRay ((0+e*1:ℝ):OrientationCircle)=P _+r • orientationRay ((0+e*0:ℝ):OrientationCircle)
    exact congrArg (fun z:ℂ=>P _+r • z) (by simpa only [zero_add] using z)
  have a₀:|H (b 0)-c|<δ/2:=(path 0).2.1
  have a₁:|H (b 1)-c|<δ/2:=(path 1).2.1
  have transverse(w:ℝ)(bw:w∈Icc (H (b 0)) (H (b 1)))(q:s.carrier)(eq:X i q=π (X i (b 0))+w • m):inner ℝ m (N (coordinateToEuclidean (s.position q)))≠0:=by
    have off:|w-c|<δ:=abs_lt.mpr ⟨by linarith only [(abs_lt.mp a₀).1,bw.1,dp],by linarith only [(abs_lt.mp a₁).2,bw.2,dp]⟩
    exact trans (w-c) off q (eq.trans (equal w))
  have odd:Odd (Nat.card (E i (b 0) (b 1))):=every_positive_actual_material_return_that_is_transverse_along_its_track_and_its_entire_finite_base_fiber_advances_by_an_even_number_of_consecutive_sheets s normal (A.positive i) flat.1 b (by rw [first];exact up) loop
    (fun t=>abs_pos.mp ((by norm_num : 0<(1/2:ℝ)).trans_le (path t).2.2)) transverse (by rw [first];exact fi)
  rw [first] at odd
  change Nat.card (E i p (b 1))=j at card
  rwa [card] at odd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_common_arbitrarily_thin_uniform_material_one_turn_from_every_seed_and_ray_at_each_small_radius_has_an_odd_complete_open_fiber_rank_and_an_even_consecutive_sheet_displacement
