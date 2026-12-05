import TwoAxisHelicoid.PaperAUniformTrueRoundSingleTurnOfAnActualSheetControlsEveryOriginalMaterialNormalOnAnEntireFixedLowSlabAroundAllPolarRaysAndTheirBuffers
import TwoAxisHelicoid.PaperSlidingTheTwoOrderedEndsOfAnActualMaterialOneTurnOverAMovingBasepointTransportsItsEntireFinitePositiveTrueNormalFiberReturnRank
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
theorem the_first_whole_turn_from_any_prescribed_ray_of_a_thin_two_turn_material_lift_has_exactly_the_positive_full_fiber_rank_of_a_buffered_reference_turn_at_any_other_ray
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℝ}(ap:0<a)
    {m:E3}(unit:‖m‖=1)(κ F:C(unitInterval,s.carrier))(w:ℂ)(α β e c r d:ℝ)(dp:0<d)(sign:e=1 ∨ e= -1):
    let X:=fun p:s.carrier=>a • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection unit
    let H:=fun p:s.carrier=>inner ℝ (X p) m
    let π:=fun x:E3=>x-inner ℝ x m • m
    let E:=fun p q:s.carrier=>{h:ℝ|h∈Ioo (H p) (H q) ∧ π (X p)+h • m∈range X}
    (∀t:unitInterval,P (X (κ t))=w+r • orientationRay ((α+e*t.val:ℝ):OrientationCircle) ∧
      |H (κ t)-c|≤4*d ∧ ∀v:s.carrier,dist (X v) (X (κ t))≤5*d → 1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))|) →
    H (κ 0)<H (κ 1) → (E (κ 0) (κ 1)).Finite →
    (∀t:unitInterval,P (X (F t))=w+r • orientationRay ((β+e*(2*t.val):ℝ):OrientationCircle) ∧ |H (F t)-c|≤d/4) →
    ∃b:C(unitInterval,s.carrier),(∀t:unitInterval,∃u:unitInterval,u.val=t.val/2 ∧ b t=F u) ∧ b 0=F 0 ∧
      H (b 0)<H (b 1) ∧ (E (b 0) (b 1)).Finite ∧ Nat.card (E (b 0) (b 1))=Nat.card (E (κ 0) (κ 1)) ∧
      ∀t:unitInterval,P (X (b t))=w+r • orientationRay ((β+e*t.val:ℝ):OrientationCircle) ∧
        1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position (b t))))|:=by
  intro X P H π E data up small trace
  let ray:=fun x:ℝ=>orientationRay (x:OrientationCircle)
  have cap:=a_single_uniformly_traversed_ranked_material_circle_with_a_transverse_buffer_controls_a_full_original_low_tube_at_every_ray_of_that_same_circle X (fun v=>N (coordinateToEuclidean (s.position v))) unit κ w α e c r d dp sign data
  obtain ⟨k,kr,phase⟩:=(every_two_real_polar_starting_rays_differ_by_less_than_one_full_turn_in_either_chosen_direction_with_the_same_identity_persisting_at_every_real_parameter β α e sign).1
  have periodic:=(every_two_real_polar_starting_rays_differ_by_less_than_one_full_turn_in_either_chosen_direction_with_the_same_identity_persisting_at_every_real_parameter β β e sign).2
  have loop:P (X (κ 1))=P (X (κ 0)):=by
    rw [(data 1).1,(data 0).1]
    have h:=(every_two_real_polar_starting_rays_differ_by_less_than_one_full_turn_in_either_chosen_direction_with_the_same_identity_persisting_at_every_real_parameter α α e sign).2 0
    change w+r • ray (α+e*1)=w+r • ray (α+e*0)
    exact congrArg (fun z:ℂ=>w+r • z) (by simpa only [zero_add] using h)
  let at₁:C(unitInterval,unitInterval):=⟨fun t=>⟨(k+t.val)/2,by constructor <;> linarith only [kr.1,kr.2,t.property.1,t.property.2]⟩,by fun_prop⟩
  let b₁:=F.comp at₁
  have agree(t:unitInterval):P (X (b₁ t))=P (X (κ t)):=by
    change P (X (F (at₁ t)))=_
    rw [(trace _).1,(data t).1]
    change w+r • ray (β+e*(2*((k+t.val)/2)))=_
    rw [show 2*((k+t.val)/2)=k+t.val by ring]
    exact congrArg (fun z:ℂ=>w+r • z) (phase t.val)
  have distance(t:unitInterval):|H (b₁ t)-H (κ t)|≤5*d:=by
    have h:=abs_sub_le (H (b₁ t)) c (H (κ t))
    rw [abs_sub_comm c] at h
    have left:|H (b₁ t)-c|≤d/4:=(trace (at₁ t)).2
    have right:|H (κ t)-c|≤4*d:=(data t).2.1
    linarith only [h,left,right,dp]
  obtain ⟨rise,_,number,_⟩:=a_positive_transversely_buffered_actual_return_transfers_its_entire_open_fiber_rank_to_any_other_material_lift_of_the_same_projection_within_a_prescribed_height_distance s normal ap unit κ b₁ loop up small
    (fun t=>⟨agree t,distance t⟩) (fun t=>(data t).2.2)
  let off:=fun t:unitInterval=>k*(1-t.val)
  have offRange(t:unitInterval):0≤off t ∧ off t≤1:=by
    have room:0≤1-t.val:=sub_nonneg.mpr t.property.2
    exact ⟨mul_nonneg kr.1 room,(mul_le_mul_of_nonneg_left (show 1-t.val≤1 by linarith only [t.property.1]) kr.1).trans (by simpa only [mul_one] using kr.2.le)⟩
  let lo:C(unitInterval,unitInterval):=⟨fun t=>⟨off t/2,by constructor <;> linarith only [(offRange t).1,(offRange t).2]⟩,by dsimp [off];fun_prop⟩
  let hi:C(unitInterval,unitInterval):=⟨fun t=>⟨(off t+1)/2,by constructor <;> linarith only [(offRange t).1,(offRange t).2]⟩,by dsimp [off];fun_prop⟩
  let p:=F.comp lo
  let q:=F.comp hi
  have startL:p 0=b₁ 0:=congrArg F (Subtype.ext (by norm_num [at₁,lo,off]))
  have startH:q 0=b₁ 1:=congrArg F (Subtype.ext (by norm_num [at₁,hi,off]))
  have slice(t:unitInterval):P (X (q t))=P (X (p t)):=by
    change P (X (F (hi t)))=P (X (F (lo t)))
    rw [(trace _).1,(trace _).1]
    change w+r • ray (β+e*(2*((off t+1)/2)))=w+r • ray (β+e*(2*(off t/2)))
    rw [show 2*((off t+1)/2)=off t+1 by ring,show 2*(off t/2)=off t by ring]
    exact congrArg (fun z:ℂ=>w+r • z) (periodic (off t))
  have bound(t:unitInterval):|H (q t)-H (p t)|≤d/2:=by
    have h:=abs_sub_le (H (q t)) c (H (p t))
    rw [abs_sub_comm c] at h
    have left:|H (p t)-c|≤d/4:=(trace (lo t)).2
    have right:|H (q t)-c|≤d/4:=(trace (hi t)).2
    linarith only [h,left,right]
  obtain ⟨ordered,_,finite,card⟩:=two_actual_buffered_material_paths_over_one_moving_basepoint_transport_the_exact_original_positive_open_fiber_rank_between_their_ordered_endpoints s normal ap unit p q (by rw [startL,startH];exact rise)
    (fun t=>⟨slice t,bound t⟩) (fun t=>cap _ (p t) (trace (lo t)).1 (trace (lo t)).2)
  change Nat.card (E (b₁ 0) (b₁ 1))=Nat.card (E (κ 0) (κ 1)) at number
  change (E (p 1) (q 1)).Finite at finite
  change Nat.card (E (p 0) (q 0))=Nat.card (E (p 1) (q 1)) at card
  let half:C(unitInterval,unitInterval):=⟨fun t=>⟨t.val/2,by constructor <;> linarith only [t.property.1,t.property.2]⟩,by fun_prop⟩
  let b:=F.comp half
  have zero:b 0=F 0:=congrArg F (Subtype.ext (by norm_num [half]))
  have e₀:b 0=p 1:=congrArg F (Subtype.ext (by norm_num [half,lo,off]))
  have e₁:b 1=q 1:=congrArg F (Subtype.ext (by norm_num [half,hi,off]))
  rw [startL,startH,←e₀,←e₁] at card
  refine ⟨b,fun t=>⟨half t,rfl,rfl⟩,zero,by rw [e₀,e₁];exact ordered 1,by rwa [e₀,e₁],card.symm.trans number,?_⟩
  intro t
  have z:= (trace (half t)).1
  change P (X (b t))=w+r • ray (β+e*(2*(t.val/2))) at z
  rw [show 2*(t.val/2)=t.val by ring] at z
  exact ⟨z,cap _ (b t) z (trace (half t)).2 _ (by rw [dist_self];positivity)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_first_whole_turn_from_any_prescribed_ray_of_a_thin_two_turn_material_lift_has_exactly_the_positive_full_fiber_rank_of_a_buffered_reference_turn_at_any_other_ray
