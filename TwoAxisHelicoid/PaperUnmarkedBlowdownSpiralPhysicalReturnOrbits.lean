import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralRegularFaceLifts
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem each_exact_vertical_fiber_over_a_regular_central_face_point_has_finite_whole_support_intersection_with_every_closed_positive_band_of_sufficiently_small_nonflat_heights
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){w:E3}(reg:w∉D.P)(wl:inner ℝ n w=0):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∃r>0,∀b>0,b<r→(∀t∈Ioc (0:ℝ) b,¬IsFlatBlowdownPlane D.atlas n t)→∀α>0,
      ∃N:ℕ,∀k:ℕ,∀u:Fin k→E3,Injective u→(∀j,u j∈D.L ∧ P (u j)=P w ∧ α≤H (u j) ∧ H (u j)≤b)→k≤N:=by
  classical
  intro P H
  obtain ⟨r,rp,loc⟩:=D.over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed flat (isCompact_singleton (x:=w)) (by rintro _ ⟨⟩;exact reg)
  refine ⟨r,rp,?_⟩
  intro b bp br gap α ap
  let K:=closedBall w b ∩ (H ⁻¹' Icc α b) ∩ D.L
  have hc:Continuous H:=continuous_const.inner continuous_id
  have compact:IsCompact K:=((isCompact_closedBall w b).inter_right (isClosed_Icc.preimage hc)).inter_right D.lClosed
  have windows(q:K):∃U∈𝓝 q.val,InjOn P (U∩D.L):=by
    have pos:0<H q.val:=ap.trans_le q.property.1.2.1
    have missing:¬IsFlatBlowdownPlane D.atlas n (inner ℝ q.val n):=by
      rw [real_inner_comm]
      exact gap _ ⟨pos,q.property.1.2.2⟩
    have ns:q.val∉D.P:=by
      intro qs
      by_cases zero:q.val=0
      · exact missing (by rw [zero,inner_zero_left];exact flat)
      · exact missing (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat q.val qs zero)
    exact loc w (mem_singleton w) q.val ⟨q.property.2,ns⟩ ((mem_closedBall.mp q.property.1.1).trans_lt br) pos (q.property.1.2.2.trans_lt br) (gap _ ⟨pos,q.property.1.2.2⟩)
  choose U nb inject using windows
  obtain ⟨J,cover⟩:=compact.elim_nhds_subcover' (fun q hq=>U ⟨q,hq⟩) (fun q hq=>nb ⟨q,hq⟩)
  refine ⟨J.card,?_⟩
  intro k u ui points
  have mem(j:Fin k):u j∈K:=by
    obtain ⟨support,projection,lower,upper⟩:=points j
    have metric:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (u j) w
    change _≤dist (P (u j)) (P w)+|H (u j)-inner ℝ n w| at metric
    rw [projection,dist_self,zero_add,wl,sub_zero,abs_of_pos (ap.trans_le lower)] at metric
    exact ⟨⟨mem_closedBall.mpr (metric.trans upper),lower,upper⟩,support⟩
  have point(j:Fin k):∃i:J,u j∈U i.val:=by
    obtain ⟨q,hq⟩:=mem_iUnion.mp (cover (mem j))
    obtain ⟨qi,atq⟩:=mem_iUnion.mp hq
    exact ⟨⟨q,qi⟩,atq⟩
  choose f belong using point
  have fi:Injective f:=by
    intro i j eq
    apply ui
    exact inject (f i).val ⟨belong i,(points i).1⟩ ⟨eq ▸ belong j,(points j).1⟩ ((points i).2.1.trans (points j).2.1.symm)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f fi
end

section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(β:C(unitInterval,E3))
    (regular:∀t,β t∉D.P)(level:∀t,inner ℝ n (β t)=0):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∃C>0,∃d>0,∀y∈D.L\D.P,P y=P (β 0)→0<H y→H y<d→
      ∃γ:C(unitInterval,E3),γ 0=y ∧ ∀t,γ t∈D.atlas.leaf y ∧ P (γ t)=P (β t) ∧ H y/C≤H (γ t) ∧ H (γ t)≤C*H y:=by
  classical
  intro P H
  obtain ⟨r,rp,graph⟩:=D.a_compact_regular_face_window_has_one_common_radius_for_all_sufficiently_low_exact_positive_leaf_graphs_with_uniform_two_sided_height_control flat (isCompact_range β.continuous) (by rintro _ ⟨t,rfl⟩;exact regular t)
  let χ:C(unitInterval,ℂ):=⟨fun t=>P (β t),P.continuous.comp β.continuous⟩
  obtain ⟨k,_,glue⟩:=a_fixed_subdivision_of_time_glues_controlled_local_lifts_of_any_continuous_family_of_paths χ rp
  let c:ℝ:=(k:ℝ)*Real.log 2
  let C:=Real.exp c
  have Cp:0<C:=Real.exp_pos _
  let d:=r/C
  have dp:0<d:=div_pos rp Cp
  have compare {u v:ℝ}(up:0<u)(vp:0<v)(less:Real.log u-Real.log v≤c):u≤C*v:=by
    have h:Real.log u≤c+Real.log v:=by linarith only [less]
    have e:=Real.exp_le_exp.mpr h
    simpa only [Real.exp_add,Real.exp_log up,Real.exp_log vp,C] using e
  refine ⟨C,Cp,d,dp,?_⟩
  intro y yr exactProj yp low
  let rel:=fun (t:unitInterval) q=>q∈D.atlas.leaf y ∧ P q=χ t ∧ 0<H q
  have bound:C*H y<r:=by simpa only [mul_comm] using (lt_div_iff₀ Cp).mp low
  have lp:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  have start:rel 0 y:=⟨D.atlas.mem_leaf_self y,exactProj,yp⟩
  obtain ⟨γ,g0,all⟩:=glue rel (fun z=>Real.log (H z)) y lp start (by
    intro t q info cap
    obtain ⟨member,project,hp⟩:=info
    have top:H q<r:=(compare hp yp (abs_le.mp cap).2).trans_lt bound
    have near:dist q (β t)<r:=by
      have a:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 q (β t)
      change _≤dist (P q) (χ t)+|H q-inner ℝ n (β t)| at a
      rw [project,dist_self,zero_add,level,sub_zero,abs_of_pos hp] at a
      exact a.trans_lt top
    obtain ⟨G,base,law⟩:=graph (β t) (mem_range_self _) q (D.atlas.leaf_subset_regular yr member) near hp top
    have same:D.atlas.leaf q=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint q y).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) member
    let U:=χ ⁻¹' ball (χ t) r
    let u(j:U):ball (P q) r:=⟨χ j.val,project ▸ j.property⟩
    let f(j:unitInterval):E3:=if hj:j∈U then G (u ⟨j,hj⟩) else q
    have uc:Continuous u:=Continuous.subtype_mk (χ.continuous.comp continuous_subtype_val) _
    have fc:ContinuousOn f U:=by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (G.continuous.comp uc).congr (fun j=>by simp [f,j.property])
    have ts:t∈U:=mem_ball_self rp
    refine ⟨f,fc,?_,?_⟩
    · rw [show f t=G (u ⟨t,ts⟩) from dite_eq_left ts]
      exact base _ project
    · intro j close
      have ju:j∈U:=mem_ball.mpr close
      rw [show f j=G (u ⟨j,ju⟩) from dite_eq_left ju]
      let z:=G (u ⟨j,ju⟩)
      obtain ⟨zl,pr,lo,hi⟩:=law (u ⟨j,ju⟩)
      have zp:0<H z:=(half_pos hp).trans_le lo
      refine ⟨⟨same ▸ zl,pr,zp⟩,?_⟩
      have one:=Real.log_le_log zp hi
      have two:=Real.log_le_log (half_pos hp) lo
      rw [Real.log_mul (by norm_num) hp.ne'] at one
      rw [Real.log_div hp.ne' (by norm_num)] at two
      change |Real.log (H z)-Real.log (H q)|≤Real.log 2
      exact abs_le.mpr ⟨by linarith only [two],by linarith only [one]⟩)
  refine ⟨γ,g0,?_⟩
  intro t
  obtain ⟨⟨mem,pr,hp⟩,line⟩:=all t
  have lo:=compare yp hp (by linarith only [(abs_le.mp line).1])
  exact ⟨mem,pr,(div_le_iff₀ Cp).mpr ((mul_comm _ _).le.trans' lo),compare hp yp (abs_le.mp line).2⟩
end

section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

def positiveFacePathReturn
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(β:C(unitInterval,E3))(η:ℝ)(p q:E3):Prop:=
  ∃γ:C(unitInterval,E3),γ 0=p ∧ γ 1=q ∧ ∀t,
    γ t∈D.L\D.P ∧ γ t∈D.atlas.leaf p ∧ concentrationPlaneProjection flat.1 (γ t)=concentrationPlaneProjection flat.1 (β t) ∧ inner ℝ n (γ t)∈Ioo (0:ℝ) η

theorem every_regular_closed_central_face_path_transports_the_entire_ordered_low_positive_support_fiber_by_genuine_bidirectional_leaf_turns
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(β:C(unitInterval,E3))(loop:β 1=β 0)
    (regular:∀t,β t∉D.P)(level:∀t,inner ℝ n (β t)=0)
    {b:ℝ}(bp:0<b)(gap:∀t∈Ioc (0:ℝ) b,¬IsFlatBlowdownPlane D.atlas n t):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    let S:={q:E3|q∈D.L ∧ P q=P (β 0) ∧ 0<H q}
    ∃η>0,∃d>0,d≤η ∧ η≤b ∧
      (∀p∈S,H p<d→(∃q∈S,D.positiveFacePathReturn flat β η p q) ∧ (∃q∈S,D.positiveFacePathReturn flat β η q p)) ∧
      (∀{p q v w:E3},D.positiveFacePathReturn flat β η p q→D.positiveFacePathReturn flat β η v w→(H p<H v ↔ H q<H w)) ∧
      ∀α>0,∃N:ℕ,∀k:ℕ,∀u:Fin k→E3,Injective u→(∀i,u i∈S ∧ α≤H (u i) ∧ H (u i)≤d)→k≤N:=by
  classical
  intro P H S
  let τ:=unitInterval.symm
  let β':C(unitInterval,E3):=⟨β ∘ τ,β.continuous.comp unitInterval.continuous_symm⟩
  obtain ⟨C₁,c1,d₁,dp1,fwd⟩:=D.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed flat β regular level
  obtain ⟨C₂,c2,d₂,dp2,rev⟩:=D.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed flat β' (fun t=>regular _) (fun t=>level _)
  obtain ⟨r,rp,inject⟩:=D.over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed flat (isCompact_range β.continuous) (by rintro _ ⟨t,rfl⟩;exact regular t)
  obtain ⟨c,cp,bands⟩:=D.each_exact_vertical_fiber_over_a_regular_central_face_point_has_finite_whole_support_intersection_with_every_closed_positive_band_of_sufficiently_small_nonflat_heights flat (regular 0) (level 0)
  let η:=min r b
  have ep:0<η:=lt_min rp bp
  let d:=min (min d₁ d₂) (min (min (η/C₁) (η/C₂)) (min η (c/2)))
  have dp:0<d:=lt_min (lt_min dp1 dp2) (lt_min (lt_min (div_pos ep c1) (div_pos ep c2)) (lt_min ep (half_pos cp)))
  have de:d≤η:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have db:d≤b:=de.trans (min_le_right _ _)
  refine ⟨η,ep,d,dp,de,min_le_right _ _,?_,?_,?_⟩
  · intro p ps low
    have pr:P p=P (β 0):=ps.2.1
    have hp:0<H p:=ps.2.2
    have ns:p∉D.P:=by
      intro singular
      have nz:p≠0:=by rintro rfl;simp [H] at hp
      apply gap (H p) ⟨hp,low.le.trans db⟩
      rw [show H p=inner ℝ p n from real_inner_comm p n]
      exact a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat p singular nz
    have prg:p∈D.L\D.P:=⟨ps.1,ns⟩
    have sd:d≤ min (η/C₁) (η/C₂):=(min_le_right _ _).trans (min_le_left _ _)
    constructor
    · obtain ⟨g,g0,all⟩:=fwd p prg pr hp (low.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have ceiling:C₁*H p<η:=by simpa only [mul_comm] using (lt_div_iff₀ c1).mp (low.trans_le (sd.trans (min_le_left _ _)))
      have pos(t:unitInterval):0<H (g t):=(div_pos hp c1).trans_le (all t).2.2.1
      have regularG(t:unitInterval):=D.atlas.leaf_subset_regular prg (all t).1
      exact ⟨g 1,⟨(regularG 1).1,(all 1).2.1.trans (congrArg P loop),pos 1⟩,g,g0,rfl,fun t=>⟨regularG t,(all t).1,(all t).2.1,pos t,(all t).2.2.2.trans_lt ceiling⟩⟩
    · have start:P p=P (β' 0):=by simpa only [β',ContinuousMap.coe_mk,Function.comp_apply,τ,unitInterval.symm_zero,loop] using pr
      obtain ⟨g,g0,all⟩:=rev p prg start hp (low.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      let f:C(unitInterval,E3):=⟨g ∘ τ,g.continuous.comp unitInterval.continuous_symm⟩
      have f1:f 1=p:=by simpa [f,τ] using g0
      have own(t:unitInterval):f t∈D.atlas.leaf p:=(all (τ t)).1
      have same:D.atlas.leaf (f 0)=D.atlas.leaf p:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) (own 0)
      have proj(t:unitInterval):P (f t)=P (β t):=by simpa [f,β',τ] using (all (τ t)).2.1
      have ceiling:C₂*H p<η:=by simpa only [mul_comm] using (lt_div_iff₀ c2).mp (low.trans_le (sd.trans (min_le_right _ _)))
      have pos(t:unitInterval):0<H (f t):=(div_pos hp c2).trans_le (all (τ t)).2.2.1
      refine ⟨f 0,⟨(D.atlas.leaf_subset_regular prg (own 0)).1,proj 0,pos 0⟩,f,rfl,f1,?_⟩
      intro t
      exact ⟨D.atlas.leaf_subset_regular prg (own t),same.symm ▸ own t,proj t,pos t,(all (τ t)).2.2.2.trans_lt ceiling⟩
  · rintro p q v w ⟨g,rfl,rfl,gp⟩ ⟨f,rfl,rfl,fp⟩
    apply on_any_two_lifts_in_a_spatial_support_with_locally_injective_projection_the_strict_height_order_at_one_time_is_equivalent_to_the_same_order_at_any_other_time P H (continuous_const.inner continuous_id) D.L g f
    · exact fun t=>⟨(gp t).1.1,(fp t).1.1⟩
    · exact fun t=>(gp t).2.2.1.trans (fp t).2.2.1.symm
    · intro t
      obtain ⟨fr,_,pr,lo,hi⟩:=fp t
      have small:H (f t)<r:=hi.trans_le (min_le_left _ _)
      have near:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (f t) (β t)
      change _≤dist (P (f t)) (P (β t))+|H (f t)-inner ℝ n (β t)| at near
      rw [pr,dist_self,zero_add,level,sub_zero,abs_of_pos lo] at near
      exact inject (β t) (mem_range_self _) _ fr (near.trans_lt small) lo small (gap _ ⟨lo,hi.le.trans (min_le_right _ _)⟩)
    · intro v _ w _ pr eq
      have line:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 v w
      change _≤dist (P v) (P w)+|H v-H w| at line
      exact dist_le_zero.mp (by simpa only [pr,eq,dist_self,sub_self,abs_zero,add_zero] using line)
  · intro α ap
    have dc:d<c:=((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self cp)
    obtain ⟨N,count⟩:=bands d dp dc (fun v vh=>gap _ ⟨vh.1,vh.2.trans db⟩) α ap
    exact ⟨N,fun k u ui test=>count k u ui (fun j=>⟨(test j).1.1,(test j).1.2.1,(test j).2⟩)⟩
end

section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem every_sufficiently_low_exact_point_of_a_fixed_positive_gap_leaf_above_a_regular_face_loop_with_no_low_closed_lift_begins_an_infinite_oriented_spiral_of_whole_turns_uniformly_descending_to_zero
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(β:C(unitInterval,E3))(loop:β 1=β 0)
    (regular:∀t,β t∉D.P)(level:∀t,inner ℝ n (β t)=0)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀a∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n a):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    (∃ε>0,∀γ:C(unitInterval,E3),(∀t,γ t∈D.atlas.leaf x ∧ P (γ t)=P (β t) ∧ H (γ t)<ε)→γ 0≠γ 1)→
    ∃C>0,∃d>0,∀p∈D.atlas.leaf x,P p=P (β 0)→H p<d→
     ∃z:ℕ→E3,∃γ:ℕ→C(unitInterval,E3),z 0=p ∧
       (∀k,z k∈D.atlas.leaf x ∧ P (z k)=P (β 0)) ∧
       StrictAnti (H ∘ z) ∧ Tendsto (H ∘ z) atTop (𝓝 0) ∧
       (∀k t,γ k t∈D.atlas.leaf x ∧ P (γ k t)=P (β t) ∧ 0<H (γ k t) ∧ H (γ k t)≤C*H (z k)) ∧
       ((∀k,γ k 0=z k ∧ γ k 1=z (k+1)) ∨ (∀k,γ k 1=z k ∧ γ k 0=z (k+1))):=by
  classical
  intro P H noTurn
  obtain ⟨ε,ep,pin⟩:=noTurn
  let τ:=unitInterval.symm
  let β':C(unitInterval,E3):=⟨β ∘ τ,β.continuous.comp unitInterval.continuous_symm⟩
  obtain ⟨C₁,c1,d₁,dp1,fwd⟩:=D.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed flat β regular level
  obtain ⟨C₂,c2,d₂,dp2,rev⟩:=D.every_path_in_the_regular_central_face_lifts_on_the_very_same_positive_primary_leaf_with_two_sided_height_control_from_every_sufficiently_low_exact_seed flat β' (fun t=>regular _) (fun t=>level _)
  obtain ⟨r,rp,inj⟩:=D.over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed flat (isCompact_range β.continuous) (by rintro _ ⟨t,rfl⟩;exact regular t)
  obtain ⟨b,bp,bands⟩:=D.each_exact_vertical_fiber_over_a_regular_central_face_point_has_finite_whole_support_intersection_with_every_closed_positive_band_of_sufficiently_small_nonflat_heights flat (regular 0) (level 0)
  let C:=max 1 (max C₁ C₂)
  have oneC:1≤C:=le_max_left _ _
  have cp:0<C:=zero_lt_one.trans_le oneC
  let u:=min r (min ε (inner ℝ x n))
  have up:0<u:=lt_min rp (lt_min ep xp)
  let d:=min (u/C) (min b (min d₁ d₂))
  have dp:0<d:=lt_min (div_pos up cp) (lt_min bp (lt_min dp1 dp2))
  let S:={v:E3|v∈D.atlas.leaf x ∧ P v=P (β 0)}
  let G:=fun γ:C(unitInterval,E3)=>(∀t,γ t∈D.atlas.leaf x ∧ P (γ t)=P (β t) ∧ H (γ t)<u) ∧ ∀t,H (γ t)≤C*max (H (γ 0)) (H (γ 1))
  have positive(v:E3)(inLeaf:v∈D.atlas.leaf x):0<H v:=by
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
    change 0 < inner ℝ n v
    rw [real_inner_comm];exact all _ inLeaf
  have equal {y z:E3}(pr:P y=P z)(ht:H y=H z):y=z:=by
    apply dist_le_zero.mp
    have line:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 y z
    change dist y z≤dist (P y) (P z)+|H y-H z| at line
    simpa only [pr,ht,dist_self,sub_self,abs_zero,add_zero] using line
  have strict(γ:C(unitInterval,E3))(g:G γ):H (γ 0)≠H (γ 1):=by
    apply mt (equal ((g.1 0).2.1.trans ((congrArg P loop).symm.trans (g.1 1).2.1.symm)))
    exact pin γ (fun t=>⟨(g.1 t).1,(g.1 t).2.1,(g.1 t).2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
  have order(γ:C(unitInterval,E3))(g:G γ)(η:C(unitInterval,E3))(j:G η):H (γ 0)<H (η 0) ↔ H (γ 1)<H (η 1):=by
    apply on_any_two_lifts_in_a_spatial_support_with_locally_injective_projection_the_strict_height_order_at_one_time_is_equivalent_to_the_same_order_at_any_other_time P H (continuous_const.inner continuous_id) D.L γ η
    · exact fun t=>⟨(D.atlas.leaf_subset_regular xr (g.1 t).1).1,(D.atlas.leaf_subset_regular xr (j.1 t).1).1⟩
    · exact fun t=>(g.1 t).2.1.trans (j.1 t).2.1.symm
    · intro t
      obtain ⟨leaf,project,top⟩:=j.1 t
      have pos:=positive _ leaf
      have small:H (η t)<r:=top.trans_le (min_le_left _ _)
      have near:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (η t) (β t)
      change _≤dist (P (η t)) (P (β t))+|H (η t)-inner ℝ n (β t)| at near
      rw [project,dist_self,zero_add,level,sub_zero,abs_of_pos pos] at near
      exact inj (β t) (mem_range_self _) _ (D.atlas.leaf_subset_regular xr leaf) (near.trans_lt small) pos small (gap _ ⟨pos,top.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩)
    · exact fun _ _ _ _=>equal
  refine ⟨C,cp,d,dp,?_⟩
  intro p pl proj low
  have pm:p∈S:=⟨pl,proj⟩
  have hp:=positive p pl
  have lim:C*H p<u:=by simpa only [mul_comm] using (lt_div_iff₀ cp).mp (low.trans_le (min_le_left _ _))
  have pBound:H p<b:=low.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have small₁:H p<d₁:=low.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have small₂:H p<d₂:=low.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have inside(q:E3)(qs:q∈S):D.atlas.leaf q=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint q x).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) qs.1
  obtain ⟨z,γ,z0,spec,dec,limit,ends⟩:=sufficiently_low_bidirectional_ordered_nonclosed_loop_lifts_with_finite_positive_fiber_bands_have_an_infinite_coherent_sequence_of_whole_turns_descending_to_zero H S G (fun v hv=>positive v hv.1) pm (by
    intro q qs cut
    have pq:=positive q qs.1
    obtain ⟨g,g0,all⟩:=fwd q (D.atlas.leaf_subset_regular xr qs.1) qs.2 pq (cut.trans_lt small₁)
    have ceiling(t:unitInterval):H (g t)≤C*H q:=(all t).2.2.2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) pq.le)
    refine ⟨g,⟨fun t=>⟨inside q qs ▸ (all t).1,(all t).2.1,(ceiling t).trans_lt ((mul_le_mul_of_nonneg_left cut cp.le).trans_lt lim)⟩,?_⟩,g0,inside q qs ▸ (all 1).1,(all 1).2.1.trans (congrArg P loop)⟩
    intro t;rw [g0];exact (ceiling t).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) cp.le)) (by
    intro q qs cut
    have pq:=positive q qs.1
    have pstart:P q=P (β' 0):=by simpa only [β',ContinuousMap.coe_mk,Function.comp_apply,τ,unitInterval.symm_zero,loop] using qs.2
    obtain ⟨g,g0,all⟩:=rev q (D.atlas.leaf_subset_regular xr qs.1) pstart pq (cut.trans_lt small₂)
    let f:C(unitInterval,E3):=⟨g ∘ τ,g.continuous.comp unitInterval.continuous_symm⟩
    have f0:f 0=g 1:=by simp [f,τ]
    have f1:f 1=q:=by simpa [f,τ] using g0
    have own(t:unitInterval):f t∈D.atlas.leaf x:=inside q qs ▸ (all (τ t)).1
    have pr(t:unitInterval):P (f t)=P (β t):=by simpa [f,β',τ] using (all (τ t)).2.1
    have ceiling(t:unitInterval):H (f t)≤C*H q:=(all (τ t)).2.2.2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) pq.le)
    refine ⟨f,⟨fun t=>⟨own t,pr t,(ceiling t).trans_lt ((mul_le_mul_of_nonneg_left cut cp.le).trans_lt lim)⟩,?_⟩,f1,own 0,pr 0⟩
    intro t;rw [f1];exact (ceiling t).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) cp.le)) strict order (by
    intro t tp
    have ph:H p < inner ℝ x n:=by
      have coeff:H p≤C*H p:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right oneC hp.le
      exact (coeff.trans_lt lim).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨N,Nbound⟩:=bands (H p) hp pBound (fun v vh=>gap v ⟨vh.1,vh.2.trans ph.le⟩) t tp
    exact ⟨N,fun k f fi test=>Nbound k f fi (fun j=>⟨(D.atlas.leaf_subset_regular xr (test j).1.1).1,(test j).1.2,(test j).2⟩)⟩)
  refine ⟨z,γ,z0,fun i=>(spec i).1,dec,limit,?_,ends⟩
  intro k t
  have g: G (γ k):=(spec k).2
  have h:H (z (k+1))≤H (z k):=dec.antitone (Nat.le_succ k)
  have ht:max (H (γ k 0)) (H (γ k 1))=H (z k):=by
    rcases ends with pos|neg
    · rw [(pos k).1,(pos k).2,max_eq_left h]
    · rw [(neg k).1,(neg k).2,max_eq_right h]
  exact ⟨(g.1 t).1,(g.1 t).2.1,positive _ (g.1 t).1,ht ▸ g.2 t⟩
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem any_coherently_oriented_round_return_history_on_one_true_leaf_has_marked_continuous_full_turns_with_one_fixed_signed_angular_increment
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n x:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){R η:ℝ}(β:C(unitInterval,E3))(y:ℕ→E3)
    (mem:∀i,y i∈D.atlas.leaf x)
    (proj:∀t:unitInterval,concentrationPlaneProjection flat.1 (β t)=R • orientationRay (t.val:OrientationCircle))
    (hist:(∀i,D.positiveFacePathReturn flat β η (y i) (y (i+1))) ∨ (∀i,D.positiveFacePathReturn flat β η (y (i+1)) (y i))):
    ∃k:ℝ,|k|=2*Real.pi ∧ ∃γ:ℕ→C(unitInterval,E3),∀i,γ i 0=y i ∧ γ i 1=y (i+1) ∧
      ∀t,γ i t∈D.atlas.leaf x ∧ concentrationPlaneProjection flat.1 (γ i t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ):=by
  let P:=concentrationPlaneProjection flat.1
  have leaf(i:ℕ):D.atlas.leaf (y i)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun d=>Set.disjoint_left.mp d (D.atlas.mem_leaf_self _) (mem i)
  have ray(t:ℝ):R • orientationRay (t:OrientationCircle)=Complex.exp ((((2*Real.pi)*t:ℝ):ℂ)*I)*(R:ℂ):=by
    simp only [orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one,Complex.real_smul]
    rw [mul_comm (R:ℂ)]
  have rev(t:unitInterval):P (β (unitInterval.symm t))=Complex.exp ((((-(2*Real.pi))*t.val:ℝ):ℂ)*I)*(R:ℂ):=by
    rw [show P (β (unitInterval.symm t))=_ from proj _]
    change R • orientationRay ((1-t.val:ℝ):OrientationCircle)=_
    rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub,←AddCircle.coe_neg,ray]
    congr 2
    push_cast
    ring
  rcases hist with h|h
  · choose γ start finish path using h
    exact ⟨2*Real.pi,abs_of_pos (by positivity),γ,fun i=>⟨start i,finish i,fun t=>⟨leaf i ▸ (path i t).2.1,(path i t).2.2.1.trans ((proj t).trans (ray t.val))⟩⟩⟩
  · choose γ start finish path using h
    let δ(i:ℕ):C(unitInterval,E3):=⟨(γ i) ∘ unitInterval.symm,(γ i).continuous.comp unitInterval.continuous_symm⟩
    refine ⟨-(2*Real.pi),by rw [abs_neg,abs_of_pos (by positivity)],δ,?_⟩
    intro i
    refine ⟨by simpa [δ] using finish i,by simpa [δ] using start i,?_⟩
    intro t
    exact ⟨leaf (i+1) ▸ (path i (unitInterval.symm t)).2.1,(path i (unitInterval.symm t)).2.2.1.trans (rev t)⟩
end

section
set_option maxHeartbeats 1100000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem a_prescribed_physical_harmonic_conjugate_on_the_global_disk_controls_every_true_shallow_quadrant_with_one_sheet_orientation_exact_flux_and_exponentially_integrable_errors
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃B>0,∃d>0,∃K>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (H x) →
    ∀(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)) →
    range (fun w:complexUnitDisk=>Z (w:ℂ))=D.atlas.leaf x →
    (∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w)) →
    AnalyticOnNhd ℂ F complexUnitDisk → (∀w∈complexUnitDisk,(F w).re=H (Z w) ∧ (F w).im=φ (Z w)) →
    ∀{R δ k:ℝ},B<R → 0<δ → δ≤d → k≠0 → ∀G:C(ℂ,E3),(∀z,G z∈D.atlas.leaf x) →
    (∀z:ℂ,0<z.re → 0<z.im/k → P (G z)=Complex.exp z*(R:ℂ) ∧ 0<H (G z) ∧ H (G z)<δ*R*Real.exp (z.re/2)) →
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀z:ℂ,0<z.re → 0<z.im/k →
      let h:=H ∘ G
      let v:=φ ∘ G
      let W:=Real.sqrt (1+((fderiv ℝ h z 1)^2+(fderiv ℝ h z I)^2)/‖Complex.exp z*(R:ℂ)‖^2)
      AnalyticAt ℝ (G:ℂ→E3) z ∧ ContDiffAt ℝ ∞ v z ∧
      W*fderiv ℝ v z 1= -σ*fderiv ℝ h z I ∧ W*fderiv ℝ v z I=σ*fderiv ℝ h z 1 ∧
      (∀b:ℂ,|fderiv ℝ h z b|≤K*h z*‖b‖) ∧
      |σ*fderiv ℝ v z 1+fderiv ℝ h z I| ≤ ((K*(δ*R))^3*Real.exp (3*(1/2))/R^2)*Real.exp (-z.re/2) ∧
      |σ*fderiv ℝ v z I-fderiv ℝ h z 1| ≤ ((K*(δ*R))^3*Real.exp (3*(1/2))/R^2)*Real.exp (-z.re/2) :=by
  intro P H
  obtain ⟨B,bp,d,dp,K,kp,smooth⟩:=every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height D flat normal
  refine ⟨B,bp,d,dp,K,kp,?_⟩
  intro x xr nf Z F φ emb ran geo an rep R δ k rb δp dd kn G member bounds
  have rp:=bp.trans rb
  let C:=(K*(δ*R))^3*Real.exp (3*(1/2))/R^2
  let U:Set ℂ:={z|0<z.re ∧ 0<z.im/k}
  have op:IsOpen U:=(isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const (continuous_im.div_const k))
  have con:IsPreconnected U:=by
    rcases lt_or_gt_of_ne kn with neg|pos
    · have eq:U={z:ℂ|0<z.re}∩{z:ℂ|z.im<0}:=by ext z;change (0<z.re ∧ 0<z.im/k) ↔ _;simp only [div_pos_iff,not_lt_of_ge neg.le,neg,and_false,false_or,and_true,mem_inter_iff,mem_ofPred_eq]
      exact eq ▸ ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
    · have eq:U={z:ℂ|0<z.re}∩{z:ℂ|0<z.im}:=by ext z;change (0<z.re ∧ 0<z.im/k) ↔ _;simp only [div_pos_iff_of_pos_right pos,mem_inter_iff,mem_ofPred_eq]
      exact eq ▸ ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have forms(z:ℂ)(zu:z∈U):P (G z)=Complex.exp z*(R:ℂ) ∧ 0<H (G z) ∧ H (G z)<δ*R*Real.exp (z.re/2):=bounds _ zu.1 zu.2
  have field(z:ℂ)(zu:z∈U):AnalyticAt ℝ (G:ℂ→E3) z ∧ ∀v:ℂ,|fderiv ℝ (H ∘ G) z v| ≤ K*H (G z)*‖v‖:=by
    obtain ⟨py,hp,ht⟩:=forms z zu
    have nr:‖P (G z)‖=Real.exp z.re*R:=by rw [py,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le]
    have wide:R≤‖G z‖:=by
      calc
        R ≤ Real.exp z.re*R:=le_mul_of_one_le_left rp.le (Real.one_le_exp_iff.mpr zu.1.le)
        _ ≤ _:=by rw [←nr];exact (concentrationPlaneProjection_properties flat.1).2.2.1 _
    have light:H (G z)<d*‖G z‖:=ht.trans_le (by
      calc
        δ*R*Real.exp (z.re/2) ≤ d*R*Real.exp z.re:=mul_le_mul (mul_le_mul_of_nonneg_right dd rp.le) (Real.exp_le_exp.mpr (half_le_self zu.1.le)) (Real.exp_pos _).le (mul_nonneg dp.le rp.le)
        _ = d*‖P (G z)‖:=by rw [nr];ring
        _ ≤ _:=mul_le_mul_of_nonneg_left ((concentrationPlaneProjection_properties flat.1).2.2.1 _) dp.le)
    have near:∀ᶠ t in 𝓝 z,P (G t)=Complex.exp t*(R:ℂ):=by filter_upwards [op.mem_nhds zu] with t ht;exact (forms t ht).1
    obtain ⟨ag,_,_,grad⟩:=smooth x xr nf G member _ (Complex.ofReal_ne_zero.mpr rp.ne') z (rb.trans_le wide) ⟨hp,light⟩ near
    exact ⟨ag,grad⟩
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  obtain ⟨σ,sign,flux⟩:=connected_realized_log_sheet_flux n flat.1 G Z F φ R 0 rp emb geo an
    (fun w hw=>by simpa only [add_zero,show H (Z w)=inner ℝ (Z w) n from real_inner_comm (Z w) n] using rep w hw)
    G.continuous (fun z=>ran ▸ member z) (H ∘ G) U op con
    (fun z hz=>⟨(field z hz).1.contDiffAt,((H.analyticAt _).comp (field z hz).1).contDiffAt⟩) (by
      intro z hz
      have e:=(dec (G z)).symm
      rw [show concentrationPlaneProjection flat.1 (G z)=_ from (forms z hz).1] at e
      change G z=concentrationPlaneInclusion flat.1 (Complex.exp z*(R:ℂ))+H (G z) • n
      rwa [show H (G z)=inner ℝ (G z) n from real_inner_comm (G z) n])
  refine ⟨σ,sign,?_⟩
  intro z zx zy h v W
  have zu:z∈U:=⟨zx,zy⟩
  obtain ⟨pr,pos,ht⟩:=forms z zu
  obtain ⟨ag,grad⟩:=field z zu
  obtain ⟨sv,fx,fy⟩:=flux z zu
  have rad:0<‖Complex.exp z*(R:ℂ)‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne')))
  obtain ⟨ex,ey⟩:=log_minimal_graph_flux_cubic_error rad (mul_nonneg kp.le pos.le) (by simpa only [norm_one,mul_one] using grad 1) (by simpa only [Complex.norm_I,mul_one] using grad I) sign fx fy
  have bound:H (G z)≤(δ*R)*Real.exp ((1/2)*(z.re+1)):=ht.le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg δp.le rp.le))
  have dec:=cubic_log_height_error_majorant z rp kp (mul_pos δp rp) pos.le bound
  change (K*H (G z))^3/‖Complex.exp z*(R:ℂ)‖^2 ≤ C*Real.exp ((3*(1/2)-2)*z.re) at dec
  rw [show (3*(1/2)-2)*z.re= -z.re/2 by ring] at dec
  exact ⟨ag,sv,fx,fy,grad,ex.trans dec,ey.trans dec⟩
end

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.a_prescribed_physical_harmonic_conjugate_on_the_global_disk_controls_every_true_shallow_quadrant_with_one_sheet_orientation_exact_flux_and_exponentially_integrable_errors
