import TwoAxisHelicoid.PaperAlongAnyRegularCentralFaceLoopForbiddingLowClosedLiftsEverySufficientlyLowPointOnAFixedPositiveGapLeafBeginsOneInfiniteOrientedSequenceOfActualWholeTurnsUniformlyDescendingToZero
import TwoAxisHelicoid.PaperRoundLoopsInTheRegularCentralPlaneEnclosingAnyNonzeroTrueSingularityHaveGenuineNonclosingArbitrarilyLowLiftsOnEveryFixedPositivePrimaryGapLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- Every sufficiently low exact seed on the specified single genuine gap leaf starts a full infinite spiral. The complete successive turns converge uniformly in Euclidean space to the exact prescribed circle in the central plane. -/
theorem FirstMergerRawBlowdown.every_regular_round_face_circuit_surrounding_a_nonzero_genuine_singularity_has_infinitely_many_coherent_whole_turns_on_each_fixed_positive_gap_leaf_converging_uniformly_to_its_exact_physical_circle
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀h∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n h):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    ∃C>0,∃d>0,(∀η>0,∃p∈D.atlas.leaf x,P p=P (σ 1) ∧ H p∈Ioo (0:ℝ) (min η d)) ∧
      ∀p∈D.atlas.leaf x,P p=P (σ 1)→H p<d→
       ∃z:ℕ→E3,∃γ:ℕ→C(unitInterval,E3),z 0=p ∧ (∀k,z k∈D.atlas.leaf x ∧ P (z k)=P (σ 1)) ∧
         StrictAnti (H ∘ z) ∧ Tendsto (H ∘ z) atTop (𝓝 0) ∧
         (∀k t,γ k t∈D.atlas.leaf x ∧ P (γ k t)=c+R • (τ t:ℂ) ∧ 0<H (γ k t) ∧ H (γ k t)≤C*H (z k)) ∧
         ((∀k,γ k 0=z k ∧ γ k 1=z (k+1)) ∨ (∀k,γ k 1=z k ∧ γ k 0=z (k+1))) ∧
         ∀η>0,∀ᶠ k in atTop,∀t:unitInterval,dist (γ k t) (σ (τ t))<η:=by
  intro P H τ R c enclosed σ regular level circ
  let e:=orientationCircleHomeomorph
  have τc:Continuous τ:=e.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)
  have τ0:τ 0=1:=by simp [τ,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
  have τ1:τ 1=1:=(congrArg e (show ((1:ℝ):OrientationCircle)=0 by simp)).trans τ0
  let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp τc⟩
  have β0:β 0=σ 1:=congrArg σ τ0
  have β1:β 1=β 0:=(congrArg σ τ1).trans β0.symm
  obtain ⟨ε,ep,pin⟩:=every_actual_closed_round_projected_turn_on_any_positive_primary_gap_leaf_which_surrounds_a_nonzero_central_singularity_reaches_a_uniform_positive_height
  let r:=min (‖w‖/2) ((R-‖P w-c‖)/2)
  have posr:0<r:=lt_min (half_pos (norm_pos_iff.mpr nz)) (half_pos (sub_pos.mpr enclosed))
  have fits:r+‖P w-c‖<R:=by linarith only [show r≤(R-‖P w-c‖)/2 from min_le_right _ _,enclosed]
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|:=by
    intro v
    simpa only [map_zero,dist_zero_right,inner_zero_right,sub_zero,real_inner_comm v n] using the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 v 0
  have noTurn(g:C(unitInterval,E3))(tr:∀t,g t∈D.atlas.leaf x ∧ P (g t)=P (β t) ∧ H (g t)<ε*r):g 0≠g 1:=by
    intro equality
    let path:Path (g 0) (g 0):=⟨g,rfl,equality.symm⟩
    obtain ⟨f,factor,_⟩:=loop_as_orientation_circle path
    let G:C(Circle,E3):=f.comp e.symm
    have val(t:unitInterval):G (τ t)=g t:=by
      change f (e.symm (e (t.val:OrientationCircle)))=path t
      rw [e.symm_apply_apply];exact factor t
    have onto(u:Circle):∃t:unitInterval,τ t=u:=by
      let v:=AddCircle.equivIco (1:ℝ) 0 (e.symm u)
      let t:unitInterval:=⟨v.val,v.property.1,by simpa only [zero_add] using v.property.2.le⟩
      have eq:((t.val:ℝ):OrientationCircle)=e.symm u:=by change ((v.val:ℝ):OrientationCircle)=e.symm u;exact AddCircle.coe_equivIco
      exact ⟨t,by change e (t.val:OrientationCircle)=u;rw [eq,e.apply_symm_apply]⟩
    have land(u:Circle):G u∈D.atlas.leaf x:=by obtain ⟨t,rfl⟩:=onto u;rw [val];exact (tr t).1
    have pr(u:Circle):P (G u)=c+R • (u:ℂ):=by obtain ⟨t,rfl⟩:=onto u;rw [val];exact (tr t).2.1.trans (circ _)
    obtain ⟨u,uh⟩:=pin D ws nz wh flat P pn split posr (min_le_left _ _) fits xr xp (gap _ ⟨xp,le_rfl⟩) G G.continuous land pr
    obtain ⟨t,ut⟩:=onto u
    rw [←ut,val,real_inner_comm] at uh
    exact (tr t).2.2.not_ge uh
  obtain ⟨C,cp,d,dp,sequence⟩:=D.every_sufficiently_low_exact_point_of_a_fixed_positive_gap_leaf_above_a_regular_face_loop_with_no_low_closed_lift_begins_an_infinite_oriented_spiral_of_whole_turns_uniformly_descending_to_zero flat β β1 (fun t=>regular _) (fun t=>level _) xr xp gap ⟨ε*r,mul_pos ep posr,noTurn⟩
  refine ⟨C,cp,d,dp,?_,?_⟩
  · intro η hp
    obtain ⟨p,pl,pr,pos,small⟩:=D.every_positive_leaf_in_a_regular_central_gap_reaches_arbitrarily_low_points_of_each_exact_vertical_fiber_over_every_regular_point_of_its_whole_bottom_plane flat xr xp gap (σ 1) (regular 1) (level 1) (min η d) (lt_min hp dp)
    exact ⟨p,pl,pr,pos,small⟩
  · intro p pl pr low
    obtain ⟨z,g,z0,marks,dec,lim,tracks,ends⟩:=sequence p pl (pr.trans (congrArg P β0.symm)) low
    refine ⟨z,g,z0,fun k=>⟨(marks k).1,(marks k).2.trans (congrArg P β0)⟩,dec,lim,fun k t=>⟨(tracks k t).1,(tracks k t).2.1.trans (circ _),(tracks k t).2.2⟩,ends,?_⟩
    intro η positive
    have converge:Tendsto (fun k=>C*H (z k)) atTop (𝓝 0):=by simpa only [mul_zero,Function.comp_apply] using (tendsto_const_nhds (x:=C)).mul lim
    filter_upwards [converge.eventually_lt_const positive] with k width t
    obtain ⟨_,projection,height,bound⟩:=tracks k t
    have metric:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (g k t) (σ (τ t))
    change _≤dist (P (g k t)) (P (β t))+|H (g k t)-H (σ (τ t))| at metric
    rw [projection,dist_self,zero_add,level,sub_zero,abs_of_pos height] at metric
    exact metric.trans_lt (bound.trans_lt width)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.every_regular_round_face_circuit_surrounding_a_nonzero_genuine_singularity_has_infinitely_many_coherent_whole_turns_on_each_fixed_positive_gap_leaf_converging_uniformly_to_its_exact_physical_circle

