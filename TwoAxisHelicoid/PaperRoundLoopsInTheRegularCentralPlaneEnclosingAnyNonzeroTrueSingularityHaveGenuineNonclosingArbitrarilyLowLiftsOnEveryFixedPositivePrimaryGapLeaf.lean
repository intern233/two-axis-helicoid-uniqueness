import TwoAxisHelicoid.PaperEveryPathInTheRegularPartOfTheCentralFlatFaceLiftsOnTheVerySamePositivePrimaryLeafFromEverySufficientlyLowTrueSeedWithMultiplicativelyControlledHeight
import TwoAxisHelicoid.PaperEveryPositivePrimaryLeafInARegularCentralHeightGapHasArbitrarilyLowExactVerticalFiberIntersectionsAboveEveryRegularPointOfTheEntireFlatFace
import TwoAxisHelicoid.PaperAnyTrueSingleTurnOnAnExteriorCylinderOfAnyPositivePrimaryGapLeafSurroundingANonzeroCentralSingularityMustReachAUniformPositiveHeight
import TwoAxisHelicoid.LoopOrientationCircle
import TwoAxisHelicoid.PlaneOrientationRay
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology
/-- Each fixed primary gap leaf has nonclosed positive lifts, as low as prescribed, of any regular round loop of the face which surrounds a nonzero spatial singularity. No exterior-radius hypothesis is needed. -/
theorem FirstMergerRawBlowdown.each_fixed_positive_gap_leaf_has_arbitrarily_low_nonclosed_actual_lifts_of_every_regular_round_loop_of_its_bottom_face_which_surrounds_a_nonzero_singularity
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀h∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n h):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    let e:=orientationCircleHomeomorph
    let τ(t:unitInterval):Circle:=e (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    ∃C>0,∀δ>0,∃y∈D.atlas.leaf x,P y=P (σ 1) ∧ 0<H y ∧
      ∃γ:C(unitInterval,E3),γ 0=y ∧ γ 1≠y ∧
      ∀t,γ t∈D.atlas.leaf x ∧ P (γ t)=c+R • (τ t:ℂ) ∧ H y/C≤H (γ t) ∧ H (γ t)≤C*H y ∧ H (γ t)<δ:=by
  intro P H e τ R c surrounds σ reg face circle
  have τc:Continuous τ:=e.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)
  have τ0:τ 0=1:=by simp [τ,e,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
  let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp τc⟩
  obtain ⟨C,cp,d,dp,paths⟩:=D.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed flat β (fun t=>reg (τ t)) (fun t=>face (τ t))
  obtain ⟨ε,ep,pin⟩:=every_actual_closed_round_projected_turn_on_any_positive_primary_gap_leaf_which_surrounds_a_nonzero_central_singularity_reaches_a_uniform_positive_height
  let r:=min (‖w‖/2) ((R-‖P w-c‖)/2)
  have posr:0<r:=lt_min (half_pos (norm_pos_iff.mpr nz)) (half_pos (sub_pos.mpr surrounds))
  have fits:r+‖P w-c‖<R:=by linarith only [show r≤(R-‖P w-c‖)/2 from min_le_right _ _,surrounds]
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|:=by
    intro v
    simpa only [map_zero,dist_zero_right,inner_zero_right,sub_zero,real_inner_comm v n] using the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 v 0
  refine ⟨C,cp,?_⟩
  intro δ positiveδ
  let k:=min d ((min δ (ε*r))/C)
  have kp:0<k:=lt_min dp (div_pos (lt_min positiveδ (mul_pos ep posr)) cp)
  obtain ⟨y,yx,proj,py,low⟩:=D.every_positive_leaf_in_a_regular_central_gap_reaches_arbitrarily_low_points_of_each_exact_vertical_fiber_over_every_regular_point_of_its_whole_bottom_plane flat xr xp gap (σ 1) (reg 1) (face 1) k kp
  have start:P y=P (β 0):=by change P y=P (σ (τ 0));rw [τ0];exact proj
  have yr:=D.atlas.leaf_subset_regular xr yx
  obtain ⟨γ,g0,trace⟩:=paths y yr start py (low.trans_le (min_le_left _ _))
  have same:D.atlas.leaf y=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint y x).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) yx
  have bound:C*H y< min δ (ε*r):=by simpa only [mul_comm] using (lt_div_iff₀ cp).mp (low.trans_le (min_le_right _ _))
  have bounded(t:unitInterval):H (γ t)< min δ (ε*r):=(trace t).2.2.2.trans_lt bound
  refine ⟨y,yx,proj,py,γ,g0,?_,fun t=>⟨same ▸ (trace t).1,(trace t).2.1.trans (circle (τ t)),(trace t).2.2.1,(trace t).2.2.2,(bounded t).trans_le (min_le_left _ _)⟩⟩
  intro closed
  let loop:Path y y:=⟨γ,g0,closed⟩
  obtain ⟨f,along,_⟩:=loop_as_orientation_circle loop
  let G:C(Circle,E3):=f.comp e.symm
  have val(t:unitInterval):G (τ t)=γ t:=by
    change f (e.symm (e (t.val:OrientationCircle)))=loop t
    rw [e.symm_apply_apply];exact along t
  have onto(u:Circle):∃t:unitInterval,τ t=u:=by
    let v:=AddCircle.equivIco (1:ℝ) 0 (e.symm u)
    let t:unitInterval:=⟨v.val,v.property.1,by simpa only [zero_add] using v.property.2.le⟩
    have eq:((t.val:ℝ):OrientationCircle)=e.symm u:=by change ((v.val:ℝ):OrientationCircle)=e.symm u;exact AddCircle.coe_equivIco
    exact ⟨t,by change e (t.val:OrientationCircle)=u;rw [eq,e.apply_symm_apply]⟩
  have land(u:Circle):G u∈D.atlas.leaf x:=by obtain ⟨t,rfl⟩:=onto u;rw [val];exact same ▸ (trace t).1
  have pr(u:Circle):P (G u)=c+R • (u:ℂ):=by obtain ⟨t,rfl⟩:=onto u;rw [val];exact (trace t).2.1.trans (circle _)
  obtain ⟨u,uh⟩:=pin D ws nz wh flat P pn split posr (min_le_left _ _) fits xr xp (gap _ ⟨xp,le_rfl⟩) G G.continuous land pr
  obtain ⟨t,ut⟩:=onto u
  rw [←ut,val,real_inner_comm] at uh
  exact ((bounded t).trans_le (min_le_right _ _)).not_ge uh
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.each_fixed_positive_gap_leaf_has_arbitrarily_low_nonclosed_actual_lifts_of_every_regular_round_loop_of_its_bottom_face_which_surrounds_a_nonzero_singularity

