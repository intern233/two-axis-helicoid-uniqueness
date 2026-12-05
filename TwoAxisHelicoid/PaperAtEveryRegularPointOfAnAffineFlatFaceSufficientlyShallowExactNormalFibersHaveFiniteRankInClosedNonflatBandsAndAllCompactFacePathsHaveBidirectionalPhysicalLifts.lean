import TwoAxisHelicoid.PaperNearEveryCompactRegularPieceOfAnyAffineFlatFaceTheActualUnmarkedLimitHasUniformRelativeHeightProjectionChartsAndAllItsShallowNonflatMarksAreLocallySingleValued
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralPhysicalReturnOrbits
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
theorem on_every_regular_exact_normal_fiber_of_an_affine_face_each_small_closed_positive_nonflat_height_excess_band_has_finite_whole_support_rank
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}{h₀:ℝ}(central:IsFlatBlowdownPlane D.atlas n 0)(flat:IsFlatBlowdownPlane D.atlas n h₀){w:E3}(reg:w∉D.P)(wl:inner ℝ n w=h₀):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z-h₀
    ∃r>0,∀b>0,b<r→(∀t∈Ioc (0:ℝ) b,¬IsFlatBlowdownPlane D.atlas n (h₀+t))→∀α>0,
      ∃N:ℕ,∀k:ℕ,∀u:Fin k→E3,Injective u→(∀j,u j∈D.L ∧ P (u j)=P w ∧ α≤H (u j) ∧ H (u j)≤b)→k≤N:=by
  classical
  intro P H
  obtain ⟨r,rp,loc⟩:=D.on_each_compact_regular_affine_face_window_projection_is_locally_injective_on_the_whole_original_limit_support_at_every_sufficiently_shallow_nonflat_mark central flat (isCompact_singleton (x:=w)) (by rintro _ ⟨⟩;exact reg)
  refine ⟨r,rp,?_⟩
  intro b bp br gap α ap
  let K:=closedBall w b ∩ (H ⁻¹' Icc α b) ∩ D.L
  have hc:Continuous H:=(continuous_const.inner continuous_id).sub continuous_const
  have compact:IsCompact K:=((isCompact_closedBall w b).inter_right (isClosed_Icc.preimage hc)).inter_right D.lClosed
  have windows(q:K):∃U∈𝓝 q.val,InjOn P (U∩D.L):=by
    have pos:0<H q.val:=ap.trans_le q.property.1.2.1
    have addHt:h₀+H q.val=inner ℝ n q.val:=by dsimp only [H];ring
    have missing:¬IsFlatBlowdownPlane D.atlas n (inner ℝ q.val n):=by
      rw [real_inner_comm,←addHt]
      exact gap _ ⟨pos,q.property.1.2.2⟩
    have ns:q.val∉D.P:=by
      intro qs
      by_cases zero:q.val=0
      · exact missing (by rw [zero,inner_zero_left];exact central)
      · exact missing (a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_nonzero_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside D.lClosed flat q.val qs zero)
    exact loc w (mem_singleton w) q.val ⟨q.property.2,ns⟩ ((mem_closedBall.mp q.property.1.1).trans_lt br) pos (q.property.1.2.2.trans_lt br) (by simpa only [real_inner_comm q.val n] using missing)
  choose U nb inject using windows
  obtain ⟨J,cover⟩:=compact.elim_nhds_subcover' (fun q hq=>U ⟨q,hq⟩) (fun q hq=>nb ⟨q,hq⟩)
  refine ⟨J.card,?_⟩
  intro k u ui points
  have mem(j:Fin k):u j∈K:=by
    obtain ⟨support,projection,lower,upper⟩:=points j
    have metric:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (u j) w
    change _≤dist (P (u j)) (P w)+|inner ℝ n (u j)-inner ℝ n w| at metric
    rw [projection,dist_self,zero_add,wl,abs_of_pos (ap.trans_le lower)] at metric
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

theorem every_regular_path_in_an_affine_flat_face_admits_same_leaf_lifts_with_two_sided_excess_control_from_all_sufficiently_shallow_exact_positive_seeds
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}{h₀:ℝ}(flat:IsFlatBlowdownPlane D.atlas n h₀)(β:C(unitInterval,E3))
    (regular:∀t,β t∉D.P)(level:∀t,inner ℝ n (β t)=h₀):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z-h₀
    ∃C>0,∃d>0,∀y∈D.L\D.P,P y=P (β 0)→0<H y→H y<d→
      ∃γ:C(unitInterval,E3),γ 0=y ∧ ∀t,γ t∈D.atlas.leaf y ∧ P (γ t)=P (β t) ∧ H y/C≤H (γ t) ∧ H (γ t)≤C*H y:=by
  classical
  intro P H
  obtain ⟨r,rp,graph⟩:=D.a_compact_regular_affine_face_window_has_one_common_horizontal_graph_radius_with_two_sided_multiplicative_height_excess_control flat (isCompact_range β.continuous) (by rintro _ ⟨t,rfl⟩;exact regular t)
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
      change _≤dist (P q) (χ t)+|inner ℝ n q-inner ℝ n (β t)| at a
      rw [project,dist_self,zero_add,level,abs_of_pos hp] at a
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
end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.on_every_regular_exact_normal_fiber_of_an_affine_face_each_small_closed_positive_nonflat_height_excess_band_has_finite_whole_support_rank
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_regular_path_in_an_affine_flat_face_admits_same_leaf_lifts_with_two_sided_excess_control_from_all_sufficiently_shallow_exact_positive_seeds
