import TwoAxisHelicoid.PaperNoArbitrarilyLowClosedTrueProjectedTurnCanSurroundANoncentralAffineFaceSingularityOnAnyLeafOfAnActualUnmarkedBlowdown
import TwoAxisHelicoid.PaperInEveryAffineGapEverySufficientlyShallowMarkOfAGivenTrueLeafBeginsAnInfiniteOrderedSequenceOfSameLeafTurnsDescendingToItsFaceAlongAnyRegularLoopWithoutLowFixedReturns
import TwoAxisHelicoid.PaperOverEveryOrientedNoncentralAffineGapEachLeafOfEveryRawUnmarkedBlowdownHasOneActualGlobalHarmonicConjugateThatClustersAtEveryRealNumberOnEachPrescribedRegularFiber
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralPhysicalReturnOrbits
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
theorem every_regular_round_circuit_inside_an_affine_flat_face_around_its_genuine_singularity_has_coherent_whole_leaf_turns_converging_uniformly_to_its_physical_circle
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n w:E3}{h₀:ℝ}(central:IsFlatBlowdownPlane D.atlas n 0)(flat:IsFlatBlowdownPlane D.atlas n h₀)(nc:h₀≠0)(ws:w∈D.P)(wh:inner ℝ w n=h₀)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n-h₀)(gap:∀h∈Ioc (0:ℝ) (inner ℝ x n-h₀),¬IsFlatBlowdownPlane D.atlas n (h₀+h)):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z-h₀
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
  have xn:h₀ < inner ℝ x n:=sub_pos.mp xp
  have gap':∀d∈Ioc h₀ (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n d:=by
    intro d hd
    have same:h₀+(d-h₀)=d:=by ring
    rw [←same]
    exact gap _ ⟨sub_pos.mpr hd.1,sub_le_sub_right hd.2 _⟩
  let e:=orientationCircleHomeomorph
  have τc:Continuous τ:=e.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)
  have τ0:τ 0=1:=by simp [τ,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
  have τ1:τ 1=1:=(congrArg e (show ((1:ℝ):OrientationCircle)=0 by simp)).trans τ0
  let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp τc⟩
  have β0:β 0=σ 1:=congrArg σ τ0
  have β1:β 1=β 0:=(congrArg σ τ1).trans β0.symm
  obtain ⟨ε,ep,pin⟩:=every_closed_round_turn_on_an_actual_leaf_above_an_affine_face_encircling_its_genuine_singularity_reaches_a_uniform_positive_height_excess s
  let r:=min (captureRadius w) ((R-‖P w-c‖)/2)
  have posr:0<r:=lt_min (captureRadius_pos w) (half_pos (sub_pos.mpr enclosed))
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
    obtain ⟨u,uh⟩:=pin D ws wh central flat P pn split posr (min_le_left _ _) fits xr xn (gap' _ ⟨xn,le_rfl⟩) G G.continuous land pr
    obtain ⟨t,ut⟩:=onto u
    rw [←ut,val,real_inner_comm] at uh
    have low:= (tr t).2.2
    change inner ℝ n (g t)-h₀<ε*r at low
    linarith only [low,uh]
  obtain ⟨C,cp,d,dp,sequence⟩:=D.each_sufficiently_shallow_exact_leaf_mark_above_an_affine_face_loop_without_low_closed_lifts_begins_an_oriented_descent_to_that_face central flat β β1 (fun t=>regular _) (fun t=>sub_eq_zero.mp (level _)) xr xp gap ⟨ε*r,mul_pos ep posr,noTurn⟩
  refine ⟨C,cp,d,dp,?_,?_⟩
  · intro η hp
    obtain ⟨_,_,_,φ,_,_,_,_,_,_,_,reach⟩:=D.over_any_noncentral_affine_gap_one_fixed_actual_leaf_and_one_global_holomorphic_height_revisit_every_real_conjugate_value_on_each_regular_exact_normal_fiber central flat nc xr xn gap'
    have lev:inner ℝ (σ 1) n=h₀:=(real_inner_comm n (σ 1)).trans (sub_eq_zero.mp (level 1))
    obtain ⟨q,qm,qc,_⟩:=reach 0 (σ 1) (regular _) lev
    have hc:Continuous H:=(continuous_const.inner continuous_id).sub continuous_const
    have conv:Tendsto (H ∘ q) atTop (𝓝 0):=(level 1) ▸ hc.continuousAt.tendsto.comp qc
    obtain ⟨i,sm⟩:=(conv.eventually_lt_const (lt_min hp dp)).exists
    obtain ⟨land,pr⟩:=qm i
    have side:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xn.ne').resolve_right (fun bad=>xn.asymm (bad x (D.atlas.mem_leaf_self _)))
    have pos:0<H (q i):=by change 0 < inner ℝ n (q i)-h₀;rw [real_inner_comm];exact sub_pos.mpr (side _ land)
    exact ⟨q i,land,pr,pos,sm⟩
  · intro p pl pr low
    obtain ⟨z,g,z0,marks,dec,lim,tracks,ends⟩:=sequence p pl (pr.trans (congrArg P β0.symm)) low
    refine ⟨z,g,z0,fun k=>⟨(marks k).1,(marks k).2.trans (congrArg P β0)⟩,dec,lim,fun k t=>⟨(tracks k t).1,(tracks k t).2.1.trans (circ _),(tracks k t).2.2⟩,ends,?_⟩
    intro η positive
    have converge:Tendsto (fun k=>C*H (z k)) atTop (𝓝 0):=by simpa only [mul_zero,Function.comp_apply] using (tendsto_const_nhds (x:=C)).mul lim
    filter_upwards [converge.eventually_lt_const positive] with k width t
    obtain ⟨_,projection,height,bound⟩:=tracks k t
    have metric:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (g k t) (σ (τ t))
    have sub:inner ℝ n (g k t)-inner ℝ n (σ (τ t))=H (g k t)-H (σ (τ t)):=by dsimp only [H];ring
    rw [sub] at metric
    change _≤dist (P (g k t)) (P (β t))+|H (g k t)-H (σ (τ t))| at metric
    rw [projection,dist_self,zero_add,level,sub_zero,abs_of_pos height] at metric
    exact metric.trans_lt (bound.trans_lt width)
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_regular_round_circuit_inside_an_affine_flat_face_around_its_genuine_singularity_has_coherent_whole_leaf_turns_converging_uniformly_to_its_physical_circle
