import TwoAxisHelicoid.PaperAnOrderedTwoTurnTrueOriginalSpiralHasOneConsistentPositivePhysicalTraversalOfEachProjectedCircleAtAllRadiiAndStartingPhasesRegardlessOfItsHandedness
import TwoAxisHelicoid.PaperInTheFixedFarEquatorialConeOfEveryOriginalSurfaceOnePositiveActualMaterialReturnForAnyGivenClosedLoopFixesTheCommonPositiveOddOpenFiberRankOfEveryOtherLowTrueLift
import TwoAxisHelicoid.PaperAlongTheWholeInfiniteRealFixedPlaneOriginalSpiralTheActualMaterialInEveryGapBetweenSuccessiveTurnsIsExactlyAFixedFiniteFamilyOfContinuousTrueOriginalSheetsLabelledAtOneInnerFiber
import TwoAxisHelicoid.PaperEveryOriginalUnmarkedEmbeddedMinimalPuncturedTorusHasOneExactFixedPlaneOnWhichItsEntireProperlyEmbeddedOrderedMultiturnSpiralsExtendToInfinityWithAllNormalsAndRadiusWeightedCurvaturesUniformlyFlattening
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace
theorem one_actual_inner_reference_fiber_on_each_original_unmarked_surface_determines_a_single_angular_handedness_and_a_single_positive_odd_open_rank_for_every_low_material_lift_on_every_farther_circle_at_every_phase
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(mu:‖m‖=1)
    (fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m):
    let X:=coordinateToEuclidean ∘ s.position
    let P:=concentrationPlaneProjection mu
    ∃η>0,∃δ>0,∀a∈Ioo (0:ℝ) δ,
    let Y:=fun p:s.carrier=>a • X p
    let H:=fun p:s.carrier=>inner ℝ (Y p) m
    ∃(hand:Bool)(n:ℕ), Odd n ∧ ∀(r:Ici (1:ℝ))(y:unitInterval),
    let γ(t:unitInterval):=r.val • orientationRay ((materialOrientedFullTurnPhase hand y t).val:OrientationCircle)
    let good(f:C(unitInterval,s.carrier)):=∀t,P (Y (f t))=γ t ∧ |H (f t)|≤8*η*r.val
    let E(f:C(unitInterval,s.carrier)):={p:s.carrier|P (Y p)=r.val • orientationRay (y.val:OrientationCircle) ∧ H p∈Ioo (H (f 0)) (H (f 1))}
    (∃u:C(unitInterval,s.carrier),good u) ∧
    ∀v:C(unitInterval,s.carrier),good v → H (v 0)<H (v 1) ∧ (E v).Finite ∧ Nat.card (E v)=n:=by
  intro X P
  obtain ⟨η,ηp,δ,δp,rank⟩:=any_positive_low_original_material_lift_of_a_closed_loop_in_the_far_fixed_equatorial_cone_forces_every_other_low_lift_to_make_the_same_signed_positive_return_with_the_same_finite_odd_open_rank s normal mu fixed
  obtain ⟨e,ep,d,dp,label⟩:=one_fixed_inner_fiber_labels_all_intermediate_original_material_between_adjacent_turns_of_a_true_infinite_equatorial_spiral_everywhere_on_its_whole_semiinfinite_polar_rectangle s normal mu fixed
  obtain ⟨τ,τp,spiral⟩:=every_original_surface_with_a_fixed_physically_sampled_limit_plane_has_genuine_properly_embedded_ordered_multiturn_spirals_in_that_same_plane_all_the_way_to_infinity s normal mu fixed (1+1) (by norm_num)
  let ε:=min τ (min η e)
  have εp:0<ε:=lt_min τp (lt_min ηp ep)
  have εη:ε≤η:=(min_le_right ..).trans (min_le_left ..)
  have εe:ε≤e:=(min_le_right ..).trans (min_le_right ..)
  obtain ⟨σ,sp,exist⟩:=spiral ε ⟨εp,min_le_left ..⟩ 1 one_pos 1 le_rfl
  refine ⟨η,ηp,min σ (min δ d),lt_min sp (lt_min δp dp),?_⟩
  intro a ab Y H
  have aσ:a∈Ioo (0:ℝ) σ:=⟨ab.1,ab.2.trans_le (min_le_left ..)⟩
  have aδ:a∈Ioo (0:ℝ) δ:=⟨ab.1,ab.2.trans_le ((min_le_right ..).trans (min_le_left ..))⟩
  have ad:a∈Ioo (0:ℝ) d:=⟨ab.1,ab.2.trans_le ((min_le_right ..).trans (min_le_right ..))⟩
  obtain ⟨F,_,_,geom,order,_⟩:=exist a aσ
  let T:=Icc (0:ℝ) (1+1)
  let Q:=Ici (1:ℝ) × unitInterval
  let o:Q:=(⟨(1:ℝ),show (1:ℝ)≤1 from le_rfl⟩,0)
  let L(y:unitInterval):T:=⟨y.val,y.property.1,by linarith only [y.property.2]⟩
  let U(y:unitInterval):T:=⟨y.val+1,by linarith only [y.property.1],by linarith only [y.property.2]⟩
  let base(q:Q):=q.1.val • orientationRay (q.2.val:OrientationCircle)
  let B(q:Q):=Ioo (min (H (F (q.1,L q.2))) (H (F (q.1,U q.2)))) (max (H (F (q.1,L q.2))) (H (F (q.1,U q.2))))
  let D(q:Q):={p:s.carrier|P (Y p)=base q ∧ H p∈B q}
  have ufield(t:ℝ)(ht:ε≤t)(r:Ici (1:ℝ))(y:T):P (Y (F (r,y)))=r.val • orientationRay (y.val:OrientationCircle) ∧ |H (F (r,y))|≤8*t*r.val:=
    ⟨(geom r y).1,(geom r y).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (zero_le_one.trans r.property))⟩
  have sorted:((∀q:Q,H (F (q.1,L q.2))<H (F (q.1,U q.2))) ∨ (∀q:Q,H (F (q.1,U q.2))<H (F (q.1,L q.2)))):=order.imp (fun inc q=>inc _ _ _ rfl) (fun dec q=>dec _ _ _ rfl)
  obtain ⟨_,G,strict,all⟩:=label a ad 1 (by norm_num) F (ufield e εe) sorted
  have count(q:Q):Nat.card (D q)=Nat.card (D o):=(a_global_strictly_height_ordered_finite_array_exhausting_each_true_material_fiber_preserves_its_exact_count_at_every_parameter H D (fun i q=>G i q) strict all q).2
  obtain ⟨hand,rows⟩:=every_ordered_two_turn_original_spiral_supplies_the_same_handed_positive_material_traversal_at_every_radius_and_phase_whose_open_fiber_is_exactly_the_interturn_fiber_of_its_original_rectangle H (P ∘ Y) F (ufield η εη) order
  have data(r:Ici (1:ℝ))(y:unitInterval):
      let γ(t:unitInterval):=r.val • orientationRay ((materialOrientedFullTurnPhase hand y t).val:OrientationCircle)
      let good(f:C(unitInterval,s.carrier)):=∀t,P (Y (f t))=γ t ∧ |H (f t)|≤8*η*r.val
      let E(f:C(unitInterval,s.carrier)):={p:s.carrier|P (Y p)=base (r,y) ∧ H p∈Ioo (H (f 0)) (H (f 1))}
      Odd (Nat.card (D o)) ∧ (∃u:C(unitInterval,s.carrier),good u) ∧ ∀v:C(unitInterval,s.carrier),good v → H (v 0)<H (v 1) ∧ (E v).Finite ∧ Nat.card (E v)=Nat.card (D o):=by
    intro γ good E
    obtain ⟨cont,loop,foot,len,u,gu,up,interval⟩:=rows r y
    let γ':C(unitInterval,ℂ):=⟨γ,cont⟩
    have far(t:unitInterval):1≤‖γ' t‖:=by change 1≤‖γ t‖;rw [len];exact r.property
    have small(f:C(unitInterval,s.carrier))(gf:good f)(t:unitInterval):P (Y (f t))=γ' t ∧ |H (f t)|≤8*η*‖γ' t‖:=by
      change P (Y (f t))=γ t ∧ |H (f t)|≤8*η*‖γ t‖;rw [len];exact gf t
    obtain ⟨_,odd,transfer⟩:=rank a aδ γ' loop far u (small u gu) up
    let A(f:C(unitInterval,s.carrier)):={b:ℝ|b∈Ioo (H (f 0)) (H (f 1)) ∧ concentrationPlaneInclusion mu (γ' 0)+b • m∈range Y}
    have inj:Injective Y:=(Homeomorph.smulOfNeZero a ab.1.ne').injective.comp (surfaceCartesianEquiv.symm.injective.comp s.closedEmbedding.injective)
    have equiv(f:C(unitInterval,s.carrier)):Nonempty (E f≃A f):=by
      have read:γ' 0=base (r,y):=foot
      have eq:E f={p:s.carrier|P (Y p)=γ' 0 ∧ H p∈Ioo (H (f 0)) (H (f 1))}:=by rw [read]
      obtain ⟨e,_⟩:=actual_heights_in_an_arbitrary_vertical_fiber_of_an_embedded_material_surface_are_in_bijection_with_its_true_material_points_in_any_specified_height_set Y inj mu (γ' 0) (Ioo (H (f 0)) (H (f 1)))
      rw [eq]
      exact ⟨e⟩
    have ref:E u=D (r,y):=by dsimp only [E,D];rw [interval]
    let eU: E u≃A u:=(equiv u).some
    have paid:Nat.card (A u)=Nat.card (D o):=(Nat.card_congr eU.symm).trans ((congrArg (fun S:Set s.carrier=>Nat.card S) ref).trans (count (r,y)))
    refine ⟨paid ▸ odd,⟨u,gu⟩,?_⟩
    intro v gv
    obtain ⟨rise,fin,same⟩:=transfer v (small v gv)
    let eV:E v≃A v:=(equiv v).some
    let _ : Finite (A v):=fin
    exact ⟨rise,Finite.of_equiv (A v) eV.symm,(Nat.card_congr eV).trans (same.symm.trans paid)⟩
  exact ⟨hand,Nat.card (D o),(data o.1 o.2).1,fun r y=>(data r y).2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_actual_inner_reference_fiber_on_each_original_unmarked_surface_determines_a_single_angular_handedness_and_a_single_positive_odd_open_rank_for_every_low_material_lift_on_every_farther_circle_at_every_phase
