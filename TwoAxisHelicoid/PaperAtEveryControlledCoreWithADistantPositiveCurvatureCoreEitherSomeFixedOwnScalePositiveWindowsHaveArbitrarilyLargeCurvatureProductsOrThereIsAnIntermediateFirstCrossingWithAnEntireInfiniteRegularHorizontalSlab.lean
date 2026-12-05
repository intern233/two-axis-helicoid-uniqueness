import TwoAxisHelicoid.PaperWithUniformCurvatureControlOnEveryFixedPositiveOwnScaleWindowAndADistantGenuinePositiveCurvatureCoreTheFirstBadRadiusGivesAnIntermediateScaleWithAStrictlyPositiveUnitContact
import TwoAxisHelicoid.PaperEveryPositiveFirstCrossingZoomHasItsEntireOpenUpperUnitHalfBallRegularAndAllTrueMaterialOnEachInnerAnnulusUniformlyBoundedInItsActualScaledCurvature
import TwoAxisHelicoid.PaperEveryChosenGrowingControlOriginalCurvatureCoreAtANonzeroFlatLevelOfTheFirstMergerHasAUniformTrueEquatorialConeEstimateInItsOwnCurvatureUnitsOnTheSameFilter
import TwoAxisHelicoid.PaperTheComplementOfTheGenuineCurvatureConcentrationSetOfAnyTranslatedSecondaryZoomHasUniformTrueAllMaterialCurvatureBoundsOnANeighborhoodOfEachCompactSubset
import TwoAxisHelicoid.PaperInEverySecondaryZoomNearANonzeroOriginalFirstMergerFlatLevelTheEntireTrueCurvatureSingularSetIsOneProperClosedBilipschitzGraphOverItsTrueNormalHeights
set_option maxHeartbeats 850000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- This alternative is on the prescribed original filter. In the
second case every prescribed large curvature threshold yields a genuine
first crossing. The entire horizontal slab above zero has locally
uniform bounds for all sheets in its own scales. -/
theorem every_controlled_first_merger_core_with_a_distant_positive_curvature_core_has_unbounded_products_in_fixed_positive_windows_or_first_crossings_with_an_entire_singularity_free_horizontal_slab:
    ∃γ>0,∃η>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){n w:E3},
    IsFlatBlowdownPlane D.atlas n 0→w≠0→inner ℝ w n=0→∀{ν:E3→E3},IsGeometricUnitNormalField s.image ν→
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    let κ:=fun i=>surfaceCurvatureScale (fun q=>a i • s.position q)
    ∀p q:ℕ→s.carrier,Tendsto (fun i=>X i (p i)) (D.l:Filter ℕ) (𝓝 w)→Tendsto (fun i=>κ i (p i)) (D.l:Filter ℕ) atTop→
    (∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀v:s.carrier,HasShortPhysicalPath (X i) (p i) v (K/κ i (p i))→κ i v≤2*κ i (p i))→
    let d:=fun i (v:s.carrier)=>dist (X i v) (X i (p i))
    let h:=fun i (v:s.carrier)=>inner ℝ (X i v-X i (p i)) n
    Tendsto (fun i=>d i (q i)) (D.l:Filter ℕ) (𝓝 0)→(∀ᶠ i in (D.l:Filter ℕ),0≤h i (q i))→Tendsto (fun i=>d i (q i)*κ i (q i)) (D.l:Filter ℕ) atTop→
    (∀C>0,∃K>0,∀ᶠ i in (D.l:Filter ℕ),∃v:s.carrier,0≤h i v ∧ d i v*κ i (p i)≤K ∧ C<d i v*κ i v) ∨
    ∃C>0,∀B≥C,∃z:ℕ→s.carrier,
      let t:=fun i=>d i (z i)
      let o:=fun i=>X i (p i)
      let Z:=fun i (v:s.carrier)=>(t i)⁻¹ • (X i v-o i)
      let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
      let H:=B+2+γ⁻¹
      ∃v:E3,‖v‖=1 ∧ γ≤ inner ℝ v n ∧ Tendsto (fun i=>Z i (z i)) (D.l:Filter ℕ) (𝓝 v) ∧
        Tendsto t (D.l:Filter ℕ) (𝓝 0) ∧ Tendsto (fun i=>t i*κ i (p i)) (D.l:Filter ℕ) atTop ∧
        (∀ᶠ i in (D.l:Filter ℕ),0<t i ∧ t i≤d i (q i) ∧ γ*t i<h i (z i) ∧ H≤t i*κ i (z i) ∧
          (∀v:s.carrier,0≤h i v→d i v<t i→d i v*κ i v<H) ∧ (H=t i*κ i (z i) ∨ IsLocalMin (d i) (z i))) ∧
        (0:E3)∈S ∧ (∀x:E3,0< inner ℝ x n→inner ℝ x n<η→x∉S) ∧
        ∀A:Set E3,IsCompact A→(∀x∈A,0< inner ℝ x n ∧ inner ℝ x n<η)→
          ∃U:Set E3,IsOpen U ∧ A⊆U ∧ ∃L>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,Z i u∈U→t i*κ i u≤L := by
  classical
  obtain ⟨γ,gp,conical⟩:=every_growing_control_core_at_a_nonzero_first_merger_flat_level_controls_every_original_sheet_in_its_true_equatorial_cone_from_a_fixed_multiple_of_its_own_curvature_length
  obtain ⟨η,ep,shape⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  refine ⟨γ,gp,η,ep,?_⟩
  intro s core a D n w flat nz wh ν normal X κ p q pw pc cap d h qz above grow
  let bounded:=fun C:ℝ=>∀K>0,∀ᶠ i in (D.l:Filter ℕ),∀v:s.carrier,0≤h i v→d i v*κ i (p i)≤K→d i v*κ i v≤C
  by_cases good:∃C>0,bounded C
  · right
    obtain ⟨C,cp,uniform⟩:=good
    refine ⟨C,cp,?_⟩
    intro B bc
    have fin:bounded B:=fun K kp=>(uniform K kp).mono (fun _ facts v sgn small=>(facts v sgn small).trans bc)
    have cone:=conical D flat nz wh normal p pw pc cap
    obtain ⟨z,v,vu,vh,lim,tiny,large,event⟩:=finite_positive_halfspace_control_at_a_core_and_a_distant_positive_curvature_mark_produce_a_first_crossing_scale_far_above_the_core_length_with_a_strictly_positive_unit_contact s D.marks.positive p q n (cp.trans_le bc) gp qz above grow fin cone
    let t:=fun i=>d i (z i)
    let o:=fun i=>X i (p i)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    have tp:∀ᶠ i in (D.l:Filter ℕ),0<t i:=event.mono fun _ f=>f.1
    obtain ⟨origin,ball,_⟩:=every_first_crossing_zoom_with_bounded_positive_inner_distance_curvature_product_has_its_origin_genuinely_singular_and_its_entire_open_positive_unit_half_ball_regular s p n tp large (event.mono fun _ f=>f.2.2.2.2.1)
    obtain ⟨_,angle,_,_,_,_⟩:=shape D nz wh flat normal tp tiny pw
    have strip(x:E3)(positive:0< inner ℝ x n)(small:inner ℝ x n<η):x∉S:=by
      intro hit
      have le:=angle x hit 0 origin
      simp only [dist_zero_right,inner_zero_left,sub_zero,abs_of_pos positive] at le
      have norm:‖x‖<1:=by nlinarith only [le,small,ep]
      exact ball x positive norm hit
    refine ⟨z,v,vu,vh,lim,tiny,large,event,origin,strip,?_⟩
    intro A compact inA
    exact every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o D.l compact (fun x hx=>strip x (inA x hx).1 (inA x hx).2)
  · left
    intro C cp
    by_contra miss
    apply good
    refine ⟨C,cp,?_⟩
    intro K kp
    have no:¬∀ᶠ i in (D.l:Filter ℕ),∃v:s.carrier,0≤h i v ∧ d i v*κ i (p i)≤K ∧ C<d i v*κ i v:=fun yes=>miss ⟨K,kp,yes⟩
    filter_upwards [Ultrafilter.eventually_not.mpr no] with i away v sgn small
    exact le_of_not_gt (fun gt=>away ⟨v,sgn,small,gt⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_controlled_first_merger_core_with_a_distant_positive_curvature_core_has_unbounded_products_in_fixed_positive_windows_or_first_crossings_with_an_entire_singularity_free_horizontal_slab
