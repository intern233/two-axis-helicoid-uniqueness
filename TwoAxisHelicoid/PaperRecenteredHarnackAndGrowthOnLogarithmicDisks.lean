import TwoAxisHelicoid.PaperRecenteredJointUnitLogarithmicSteps
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit

section
set_option maxHeartbeats 1100000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem the_actual_height_on_each_whole_finite_logarithmic_disk_of_a_shallow_nonflat_primary_leaf_is_bounded_by_one_universal_constant_times_exp_of_one_quarter_the_log_distance_from_its_seed
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {L:ℝ}(lp:0<L):
    let P:=concentrationPlaneProjection flat.1
    ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬D.flatPlane n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℂ→E3,G 0=y ∧ ContinuousOn G (closedBall 0 L) ∧
        ∀z∈closedBall (0:ℂ) L,G z∈D.leaf y ∧ P (G z)=Complex.exp z*P y ∧
          inner ℝ (G z) n∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*inner ℝ y n) := by
  intro P
  obtain ⟨W,wp,grow⟩:=a_universal_fixed_width_of_logarithmic_disks_controls_the_separation_of_two_ordered_actual_minimal_graphs_along_an_arbitrarily_long_radial_segment_by_the_fourth_root_of_its_physical_radius_ratio
  let T:=L+W+1
  have tp:0<T:=by dsimp only [T];positivity
  let K:Set ℂ:=closedBall 0 T
  have zero:(0:ℂ)∈K:=mem_closedBall_self tp.le
  have lower(z:ℂ)(zk:z∈K):-T≤z.re:=by
    have normz:‖z‖≤T:=by simpa only [K,mem_closedBall,dist_zero_right] using zk
    linarith only [(abs_le.mp (Complex.abs_re_le_norm z)).1,normz]
  obtain ⟨B,bp,d,dp,draw⟩:=every_finite_logarithmic_window_about_a_shallow_nonflat_exterior_seed_carries_its_same_physical_leaf_height_as_a_genuine_ordered_minimal_graph_on_the_whole_interior D flat normal (isCompact_closedBall _ _) zero tp.le lower
  refine ⟨B,bp,d,dp,?_⟩
  intro y yr far nf hy
  let b:=Complex.log (P y)
  obtain ⟨Y,yb,cy,props,pair⟩:=draw y yr far nf hy
  have eb:Complex.exp b=P y:=Complex.exp_log (norm_pos_iff.mp (bp.trans far))
  have narrow:closedBall (0:ℂ) L⊆K:=closedBall_subset_closedBall (by dsimp only [T];linarith)
  have shift(z:ℂ):z+b-b=z:=add_sub_cancel_right z b
  refine ⟨fun z=>Y (z+b),by simpa only [zero_add] using yb,cy.comp (continuous_id.add continuous_const).continuousOn (fun z hz=>by change z+b-b∈K;rw [shift];exact narrow hz),?_⟩
  intro z hz
  have zk:z+b-b∈K:=by rw [shift];exact narrow hz
  obtain ⟨leaf,proj,pos⟩:=props (z+b) zk
  have balls(q:ℂ)(hq:q∈closedBall b L):closedBall q W⊆(fun z=>z-b) ⁻¹' interior K:=by
    intro u hu
    have small:dist u b<T:=lt_of_le_of_lt (dist_triangle u q b) (by dsimp only [T];linarith only [mem_closedBall.mp hu,mem_closedBall.mp hq])
    apply (interior_maximal ball_subset_closedBall isOpen_ball)
    simpa only [mem_ball,dist_zero_right,←dist_eq_norm] using small
  have atz:z+b∈closedBall b L:=by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hz
  have est:=grow pair (convex_closedBall b L) balls atz (mem_closedBall_self lp.le)
  have length:‖b-(z+b)‖=‖z‖:=by rw [show b-(z+b)=-z by abel,norm_neg]
  change inner ℝ (Y (z+b)) n-0 ≤ minimalGraphSeparationHarnackConstant^2*Real.exp (‖b-(z+b)‖/4)*(inner ℝ (Y b) n-0) at est
  rw [sub_zero,sub_zero,length,yb] at est
  exact ⟨leaf,by simpa only [Complex.exp_add,eb] using proj,pos,est⟩
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem on_actual_primary_leaves_growing_logarithmic_steps_of_length_N_over_five_through_moving_marks_cost_only_one_universal_height_factor
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
      ∀N:ℕ,0<N → ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀u:C(T,ℂ),(∀t,‖u t‖≤(N:ℝ)/5) →
      (∀t,p t∈D.leaf x ∧ B<Real.exp (-(N:ℝ))*‖P (p t)‖ ∧ 0<h (p t) ∧ A^N*h (p t)<d*(Real.exp (-(N:ℝ))*‖P (p t)‖)) →
      ∃F:C(T,E3),(∀t,u t=0 → F t=p t) ∧ ∀t,F t∈D.leaf x ∧ P (F t)=Complex.exp (u t)*P (p t) ∧ h (F t)∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant*h (p t)):=by
  intro P h
  obtain ⟨A,a1,R,rp,δ,δp,draw⟩:=moving_marks_on_one_actual_nonflat_primary_leaf_admit_joint_logarithmic_steps_of_integer_radius_with_explicit_inner_radius_and_heights D flat normal
  obtain ⟨S,_,κ,κp,H⟩:=on_every_genuine_shallow_primary_logarithmic_disk_one_universal_harnack_factor_controls_the_height_on_its_central_fifth_independently_of_its_radius D flat normal
  refine ⟨A,a1,max R S,rp.trans_le (le_max_left _ _),min δ κ,lt_min δp κp,?_⟩
  intro x xr nf N np T _ p u size marks
  let K:=closedBall (0:ℂ) (N:ℝ)
  let p':C(T×K,E3):=⟨fun q=>p q.1,p.continuous.comp continuous_fst⟩
  let u':C(T×K,ℂ):=⟨fun q=>q.2.val,continuous_subtype_val.comp continuous_snd⟩
  have nr:0<(N:ℝ):=by exact_mod_cast np
  have size'(t:T×K):‖u' t‖≤N:=by simpa only [u',ContinuousMap.coe_mk,K,mem_closedBall,dist_zero_right] using t.2.property
  have lo(t:T):0≤Real.exp (-(N:ℝ))*‖P (p t)‖:=mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  obtain ⟨F,center,all⟩:=draw x xr nf N np p' u' size' (by intro q;obtain ⟨m,f,ps,l⟩:=marks q.1;exact ⟨m,(le_max_left _ _).trans_lt f,ps,l.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (lo q.1))⟩)
  let zero:K:=⟨0,mem_closedBall_self nr.le⟩
  let U:T→K:=fun t=>⟨u t,by rw [mem_closedBall,dist_zero_right];exact (size _).trans (by linarith)⟩
  have cu:Continuous U:=Continuous.subtype_mk u.continuous _
  let Q:C(T,E3):=⟨fun t=>F (t,U t),F.continuous.comp (continuous_id.prodMk cu)⟩
  refine ⟨Q,fun t eq=>center (t,U t) eq,?_⟩
  intro t
  let G:C(K,E3):=⟨fun z=>F (t,z),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨m,far,hp,low⟩:=marks t
  have cp:P (p t)≠0:=by
    intro bad
    rw [bad,norm_zero,mul_zero] at far
    linarith [(le_max_left R S)]
  have bound:=H x xr nf nr G cp (by
    intro z
    obtain ⟨mem,pr,ps,ub⟩:=all (t,z)
    have sizeZ:=size' (t,z)
    have wide:Real.exp (-(N:ℝ))*‖P (p t)‖≤‖G z‖:=by
      apply le_trans _ ((concentrationPlaneProjection_properties flat.1).2.2.1 _)
      change Real.exp (-(N:ℝ))*‖P (p t)‖≤‖P (F (t,z))‖
      rw [pr,norm_mul,Complex.norm_exp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp ((Complex.abs_re_le_norm _).trans sizeZ)).1) (norm_nonneg _)
    refine ⟨mem,pr,((le_max_right _ _).trans_lt far).trans_le wide,ps,ub.trans_lt (low.trans_le ?_)⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (lo t)).trans (mul_le_mul_of_nonneg_left wide κp.le)) (U t) zero (size t) (by change ‖(0:ℂ)‖≤_;rw [norm_zero];positivity)
  have init:G zero=p t:=center (t,zero) rfl
  rw [init] at bound
  exact ⟨(all (t,U t)).1,(all (t,U t)).2.1,(all (t,U t)).2.2.1,bound⟩
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem there_is_a_fixed_positive_radial_logarithmic_step_whose_actual_exterior_primary_patch_from_every_sufficiently_shallow_nonflat_seed_improves_relative_height_and_retains_any_prescribed_angular_margin
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    ∃L>0,∀V>0,∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬D.flatPlane n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℂ→E3,G 0=y ∧ ContinuousOn G (closedBall 0 (L+V)) ∧
        (∀z∈closedBall (0:ℂ) (L+V),G z∈D.leaf y ∧ P (G z)=Complex.exp z*P y ∧
          inner ℝ (G z) n∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*inner ℝ y n)) ∧
        inner ℝ (G (L:ℂ)) n ≤ Real.exp (L/2)*inner ℝ y n := by
  intro P
  let C:=minimalGraphSeparationHarnackConstant
  let H:=C^2+2
  have hp:1<H:=by dsimp only [H];linarith only [sq_nonneg C]
  let L:=4*Real.log H
  have lp:0<L:=mul_pos (by norm_num) (Real.log_pos hp)
  have q:Real.exp (L/4)=H:=by rw [show L/4=Real.log H by dsimp only [L];ring,Real.exp_log (zero_lt_one.trans hp)]
  have fac:C^2*Real.exp (L/4)≤Real.exp (L/2):=by
    rw [show L/2=L/4+L/4 by ring,Real.exp_add,q]
    exact mul_le_mul_of_nonneg_right (show C^2≤H by dsimp only [H];linarith) (zero_lt_one.trans hp).le
  refine ⟨L,lp,?_⟩
  intro V vp
  obtain ⟨B,bp,d,dp,draw⟩:=the_actual_height_on_each_whole_finite_logarithmic_disk_of_a_shallow_nonflat_primary_leaf_is_bounded_by_one_universal_constant_times_exp_of_one_quarter_the_log_distance_from_its_seed D flat normal (add_pos lp vp)
  refine ⟨B,bp,d,dp,?_⟩
  intro y yr large nf low
  obtain ⟨G,center,cont,all⟩:=draw y yr large nf low
  have normL:‖(L:ℂ)‖=L:=by rw [Complex.norm_real,Real.norm_of_nonneg lp.le]
  have zin:(L:ℂ)∈closedBall (0:ℂ) (L+V):=by rw [mem_closedBall,dist_zero_right,normL];linarith
  have hz:=(all _ zin).2.2.2
  rw [normL] at hz
  exact ⟨G,center,cont,all,hz.trans (mul_le_mul_of_nonneg_right fac low.1.le)⟩
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem through_every_moving_family_of_marks_on_one_true_nonflat_primary_leaf_one_can_lift_logarithmic_angular_displacements_up_to_N_times_J_over_five_with_height_at_most_one_harnack_factor_per_step
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    let C:=minimalGraphSeparationHarnackConstant
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
      ∀N J:ℕ,0<N → 0<J → ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀θ:C(T,ℝ),(∀t,|θ t|≤(N:ℝ)*J/5) →
      (∀t,p t∈D.leaf x ∧ B<Real.exp (-(N:ℝ))*‖P (p t)‖ ∧ 0<h (p t) ∧ A^N*(C^J*h (p t))<d*(Real.exp (-(N:ℝ))*‖P (p t)‖)) →
      ∃F:C(T,E3),(∀t,θ t=0 → F t=p t) ∧ ∀t,F t∈D.leaf x ∧ P (F t)=Complex.exp ((θ t:ℂ)*I)*P (p t) ∧ h (F t)∈Ioc (0:ℝ) (C^J*h (p t)):=by
  intro P h C
  obtain ⟨A,a1,B,bp,d,dp,step⟩:=on_actual_primary_leaves_growing_logarithmic_steps_of_length_N_over_five_through_moving_marks_cost_only_one_universal_height_factor D flat normal
  refine ⟨A,a1,B,bp,d,dp,?_⟩
  intro x xr nf N J np jp T _ p θ size marks
  have c1:1≤C:=sector_harnack_constant_one_le
  have jr:0<(J:ℝ):=by exact_mod_cast jp
  have jn:(J:ℂ)≠0:=by exact_mod_cast jp.ne'
  let v:C(T,ℂ):=⟨fun t=>((θ t/(J:ℝ):ℝ):ℂ)*I,by fun_prop⟩
  have dim(t:T):‖v t‖≤(N:ℝ)/5:=by
    change ‖((θ t/(J:ℝ):ℝ):ℂ)*I‖≤_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos jr,div_le_iff₀ jr]
    exact (size t).trans_eq (by ring)
  have build(i:ℕ)(ile:i≤J):∃f:C(T,E3),(∀t,θ t=0 → f t=p t) ∧ ∀t,f t∈D.leaf x ∧
      P (f t)=Complex.exp ((i:ℂ)*v t)*P (p t) ∧ h (f t)∈Ioc (0:ℝ) (C^i*h (p t)):=by
    induction i with
    | zero =>
      refine ⟨p,fun _ _=>rfl,fun t=>⟨(marks t).1,?_,(marks t).2.2.1,?_⟩⟩ <;> simp
    | succ i ih =>
      have il:=Nat.le_trans (Nat.le_succ i) ile
      obtain ⟨f,center,good⟩:=ih il
      have rad(t:T):‖P (f t)‖=‖P (p t)‖:=by
        rw [(good t).2.1,norm_mul,Complex.norm_exp]
        simp [v,Complex.mul_re,Complex.mul_im]
      obtain ⟨g,zero,more⟩:=step x xr nf N np f v dim (by
        intro t
        rw [rad]
        refine ⟨(good t).1,(marks t).2.1,(good t).2.2.1,?_⟩
        apply lt_of_le_of_lt _ (marks t).2.2.2
        exact mul_le_mul_of_nonneg_left ((good t).2.2.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 il) (marks t).2.2.1.le)) (pow_nonneg (zero_le_one.trans a1) _))
      refine ⟨g,fun t tz=>(zero t (by simp [v,tz])).trans (center t tz),?_⟩
      intro t
      obtain ⟨m,pr,hp,up⟩:=more t
      refine ⟨m,?_,hp,up.trans ((mul_le_mul_of_nonneg_left (good t).2.2.2 (zero_le_one.trans c1)).trans_eq ?_)⟩
      · rw [pr,(good t).2.1,←mul_assoc,←Complex.exp_add]
        congr 2
        push_cast
        ring
      · rw [pow_succ];ring
  obtain ⟨F,center,all⟩:=build J le_rfl
  refine ⟨F,center,fun t=>⟨(all t).1,?_,(all t).2.2⟩⟩
  rw [(all t).2.1]
  congr 2
  change (J:ℂ)*(((θ t/(J:ℝ):ℝ):ℂ)*I)=_
  push_cast
  field_simp
end

end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.the_actual_height_on_each_whole_finite_logarithmic_disk_of_a_shallow_nonflat_primary_leaf_is_bounded_by_one_universal_constant_times_exp_of_one_quarter_the_log_distance_from_its_seed
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.on_actual_primary_leaves_growing_logarithmic_steps_of_length_N_over_five_through_moving_marks_cost_only_one_universal_height_factor
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.there_is_a_fixed_positive_radial_logarithmic_step_whose_actual_exterior_primary_patch_from_every_sufficiently_shallow_nonflat_seed_improves_relative_height_and_retains_any_prescribed_angular_margin
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.through_every_moving_family_of_marks_on_one_true_nonflat_primary_leaf_one_can_lift_logarithmic_angular_displacements_up_to_N_times_J_over_five_with_height_at_most_one_harnack_factor_per_step
