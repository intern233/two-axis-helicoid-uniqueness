import TwoAxisHelicoid.PaperAtEachGenuineNonzeroSingularityEverySufficientlySmallSpecifiedTrueRoundCircleHasAnActualUniformOneTurnOfLengthAtMostEightPiTimesItsRadiusAndUniformPositiveFullReturnRank
import TwoAxisHelicoid.PaperAThinTwoTurnActualLiftStartingAtAnyPrescribedRayInheritsTheExactPositiveOneTurnRankOfOneBufferedCircleEvenWhenTheReferenceBasepointIsDifferent
import TwoAxisHelicoid.PaperAnActualOnceTraversedPolarRayCoordinatesCircleFromAnySpecifiedStartingRayInEitherDirectionHasPhysicalSpeedAndTotalLengthBoundedByEightPiTimesItsTrueRadius
import TwoAxisHelicoid.PaperAtEveryGenuineNonzeroFlatLevelSingularityBothTrueDoubleTurnsFromAnyPrescribedRayLiftInsideAnArbitrarilyThinPhysicalSlabFromEverySufficientlyLowActualOriginalSeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem all_actual_low_physical_seeds_at_any_prescribed_ray_of_every_sufficiently_small_round_circle_about_a_nonzero_singularity_return_in_an_arbitrarily_thin_slab_with_identical_positive_bounded_rank_and_length_at_most_eight_pi_r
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
      ∃(e:ℝ)(j:ℕ),(e=1 ∨ e= -1) ∧ (j:ℝ)≤M ∧ ∀β:ℝ,∀ε>0,∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,∀v:ℝ,|v|<h →
        X i p=z+J (r • orientationRay (β:OrientationCircle))+v • m →
        ∃b:C(unitInterval,s.carrier),b 0=p ∧ (∀t:unitInterval,
          P (X i (b t))=P z+r • orientationRay ((β+e*t.val:ℝ):OrientationCircle) ∧
          |inner ℝ (X i (b t)) m-c|<ε ∧ 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (b t))))|) ∧
          inner ℝ (X i p) m < inner ℝ (X i (b 1)) m ∧ (E i p (b 1)).Finite ∧ Nat.card (E i p (b 1))=j ∧
          (∀u t:unitInterval,dist (X i (b u)) (X i (b t))≤(8*Real.pi*r)*dist u t) ∧
          eVariationOn (fun t=>X i (b t)) univ≤ENNReal.ofReal (8*Real.pi*r):=by
  intro X P J π E
  obtain ⟨η,R,M,ep,_,rp,mp,ref⟩:=every_sufficiently_small_genuine_euclidean_circle_at_a_specified_nonzero_flat_level_singularity_has_an_exact_uniformly_parametrized_material_turn_of_length_at_most_eight_pi_r_and_positive_full_return_rank_bounded_independently_of_the_radius s normal finer shr A sing regular hits miss nz zs level flat
  have zn:=norm_pos_iff.mpr nz
  refine ⟨min R (‖z‖/2),M,lt_min rp (half_pos zn),mp,?_⟩
  intro r rr
  have rad:=rr.1
  have bound:r≤R:=rr.2.trans (min_le_left _ _)
  have small:r<‖z‖:=(rr.2.trans (min_le_right _ _)).trans_lt (half_lt_self zn)
  let d:=η*r
  have dp:0<d:=mul_pos ep rad
  let choicesSet:=( {1,-1}:Set ℝ) ×ˢ {j:ℕ|(j:ℝ)≤M}
  have finiteRanks:({j:ℕ|(j:ℝ)≤M}:Set ℕ).Finite:=by
    apply (Set.finite_Iic ⌈M⌉₊).subset
    intro j hj
    exact_mod_cast (show (j:ℝ)≤(⌈M⌉₊:ℝ) from hj.trans (Nat.le_ceil M))
  have fc:choicesSet.Finite:=((Set.finite_singleton (-1:ℝ)).insert 1).prod finiteRanks
  let G:=fun (v:ℝ×ℕ)(i:ℕ)=>∃(κ:C(unitInterval,s.carrier))(α:ℝ),
    (∀t:unitInterval,P (X i (κ t))=P z+r • orientationRay ((α+v.1*t.val:ℝ):OrientationCircle) ∧
      |inner ℝ (X i (κ t)) m-c|≤4*d ∧ ∀p:s.carrier,dist (X i p) (X i (κ t))≤5*d →
        1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position p)))|) ∧
    inner ℝ (X i (κ 0)) m < inner ℝ (X i (κ 1)) m ∧ (E i (κ 0) (κ 1)).Finite ∧ Nat.card (E i (κ 0) (κ 1))=v.2
  have all:∀ᶠ i in (l:Filter ℕ),∃v∈choicesSet,G v i:=by
    filter_upwards [ref r ⟨rad,bound⟩] with i witness
    obtain ⟨U,dir,φ,κ,g,_,_,up,fin,num⟩:=witness
    obtain ⟨α,_,e,sign,matchRay⟩:=any_planar_isometry_and_either_uniform_traversal_of_the_genuine_round_circle_equal_a_true_polar_ray_parameter_with_one_start_in_a_fixed_compact_turn_and_one_constant_sign U dir φ r
    refine ⟨(e,Nat.card (E i (κ 0) (κ 1))),⟨?_,num⟩,κ,α,?_,up,fin,rfl⟩
    · simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using sign
    · intro t
      exact ⟨(g t).1.trans (congrArg (fun x:ℂ=>P z+x) (matchRay t)),(g t).2⟩
  obtain ⟨⟨e,j⟩,choices,stable⟩:=(l.eventually_exists_mem_iff fc).mp all
  have sign:e=1 ∨ e= -1:=by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using choices.1
  refine ⟨e,j,sign,choices.2,?_⟩
  intro β ε eps
  let δ:=min ε (d/4)
  have δp:0<δ:=lt_min eps (by positivity)
  obtain ⟨h₁,h₁p,plus⟩:=both_prescribed_two_turn_directions_around_a_true_nonzero_flat_level_singularity_lift_from_every_low_original_material_seed_at_a_fixed_ray_with_arbitrarily_small_height_error s normal finer shr A sing regular hits miss nz zs level flat rad small β 1 δp
  obtain ⟨h₂,h₂p,minus⟩:=both_prescribed_two_turn_directions_around_a_true_nonzero_flat_level_singularity_lift_from_every_low_original_material_seed_at_a_fixed_ray_with_arbitrarily_small_height_error s normal finer shr A sing regular hits miss nz zs level flat rad small β (-1) δp
  refine ⟨min h₁ h₂,lt_min h₁p h₂p,?_⟩
  filter_upwards [stable,plus,minus] with i ⟨κ,α,refData,up,fin,rank⟩ pos neg
  let H:=fun p:s.carrier=>inner ℝ (X i p) m
  intro p v hv initial
  obtain ⟨F,seed,body⟩:∃F:C(unitInterval,s.carrier),F 0=p ∧ ∀t:unitInterval,
      P (X i (F t))=P z+r • orientationRay ((β+e*(2*t.val):ℝ):OrientationCircle) ∧ |H (F t)-c|<δ:=by
    rcases sign with rfl|rfl
    · exact pos p v (hv.trans_le (min_le_left _ _)) initial
    · exact neg p v (hv.trans_le (min_le_right _ _)) initial
  obtain ⟨b,time,first,rise,finite,count,track⟩:=the_first_whole_turn_from_any_prescribed_ray_of_a_thin_two_turn_material_lift_has_exactly_the_positive_full_fiber_rank_of_a_buffered_reference_turn_at_any_other_ray s normal (A.positive i) flat.1 κ F (P z) α β e c r d dp sign refData up fin
    (fun t=>⟨(body t).1,(body t).2.le.trans (min_le_right _ _)⟩)
  have start:b 0=p:=first.trans seed
  change H (b 0)<H (b 1) at rise
  change (E i (b 0) (b 1)).Finite at finite
  change Nat.card (E i (b 0) (b 1))=Nat.card (E i (κ 0) (κ 1)) at count
  rw [start] at rise finite count
  obtain ⟨speed,len⟩:=an_actual_polar_ray_lift_over_an_exact_once_traversed_circle_from_any_prescribed_start_has_physical_speed_and_total_variation_at_most_eight_pi_r s normal (A.positive i) flat.1 (P z) rad β e sign b track
  refine ⟨b,start,?_,rise,finite,count.trans rank,speed,len⟩
  intro t
  obtain ⟨u,_,eq⟩:=time t
  exact ⟨(track t).1,by change |H (b t)-c|<ε;rw [eq];exact (body u).2.trans_le (min_le_left _ _),(track t).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_actual_low_physical_seeds_at_any_prescribed_ray_of_every_sufficiently_small_round_circle_about_a_nonzero_singularity_return_in_an_arbitrarily_thin_slab_with_identical_positive_bounded_rank_and_length_at_most_eight_pi_r
