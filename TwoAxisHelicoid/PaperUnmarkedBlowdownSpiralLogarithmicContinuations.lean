import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralRoundColumnRecurrence
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem on_actual_primary_leaves_growing_logarithmic_steps_of_length_N_over_five_through_moving_marks_cost_only_one_universal_height_factor
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀N:ℕ,0<N → ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀u:C(T,ℂ),(∀t,‖u t‖≤(N:ℝ)/5) →
      (∀t,p t∈D.atlas.leaf x ∧ B<Real.exp (-(N:ℝ))*‖P (p t)‖ ∧ 0<h (p t) ∧ A^N*h (p t)<d*(Real.exp (-(N:ℝ))*‖P (p t)‖)) →
      ∃F:C(T,E3),(∀t,u t=0 → F t=p t) ∧ ∀t,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp (u t)*P (p t) ∧ h (F t)∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant*h (p t)):=by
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
open scoped Topology RealInnerProductSpace ContDiff

theorem through_every_moving_family_of_marks_on_one_true_nonflat_primary_leaf_one_can_lift_logarithmic_angular_displacements_up_to_N_times_J_over_five_with_height_at_most_one_harnack_factor_per_step
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    let C:=minimalGraphSeparationHarnackConstant
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀N J:ℕ,0<N → 0<J → ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀θ:C(T,ℝ),(∀t,|θ t|≤(N:ℝ)*J/5) →
      (∀t,p t∈D.atlas.leaf x ∧ B<Real.exp (-(N:ℝ))*‖P (p t)‖ ∧ 0<h (p t) ∧ A^N*(C^J*h (p t))<d*(Real.exp (-(N:ℝ))*‖P (p t)‖)) →
      ∃F:C(T,E3),(∀t,θ t=0 → F t=p t) ∧ ∀t,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp ((θ t:ℂ)*I)*P (p t) ∧ h (F t)∈Ioc (0:ℝ) (C^J*h (p t)):=by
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
  have build(i:ℕ)(ile:i≤J):∃f:C(T,E3),(∀t,θ t=0 → f t=p t) ∧ ∀t,f t∈D.atlas.leaf x ∧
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

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem on_any_true_primary_sublinear_spiral_of_a_given_embedded_harmonic_disk_one_fixed_global_horizontal_component_satisfies_its_exact_quadratic_slope_correction_law_throughout_a_deep_signed_domain
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(nf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    {L R k τ ε:ℝ}(lp:0<L)(rp:0<R)(ep:0<ε)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(V E:ℂ→E3)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>V (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>V (w:ℂ))=D.atlas.leaf x)
    (geo:∀w∈complexUnitDisk,HarmonicAt V w ∧ (inner ℝ (fderiv ℝ V w 1) (fderiv ℝ V w I)=0 ∧ ‖fderiv ℝ V w 1‖=‖fderiv ℝ V w I‖) ∧ Injective (fderiv ℝ V w)):
    let P:=concentrationPlaneProjection flat.1
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=inner ℝ (E z) n
    ContinuousOn E U → (∀z∈U,E z∈D.atlas.leaf x ∧ P (E z)=materialHorizontalLogProjection R z ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    ∃S≥(1:ℝ),∃A B:ℂ→ℂ,∃α β F:E3→ℂ,AnalyticOnNhd ℂ A complexUnitDisk ∧ AnalyticOnNhd ℂ B complexUnitDisk ∧
      (∀w∈complexUnitDisk,A w=α (V w) ∧ B w=β (V w) ∧ P (V w)=A w+starRingEnd ℂ (B w)) ∧ ContinuousOn α (D.atlas.leaf x) ∧ ContinuousOn β (D.atlas.leaf x) ∧
      (F=α ∨ F=fun q=>starRingEnd ℂ (β q)) ∧
      ∀z∈primarySignedAngularDomain S k,z∈U ∧ ContDiffAt ℝ ∞ E z ∧ DifferentiableAt ℝ h z ∧ DifferentiableAt ℝ (F ∘ E) z ∧
        ∀w:ℂ,fderiv ℝ (F ∘ E) z w=horizontalGraphConjugateError (materialCartesianSlopeOfLogHeight h R z) (w*materialHorizontalLogProjection R z):=by
  intro P U h ce all
  obtain ⟨X,_,_,jet⟩:=every_positive_physical_primary_section_with_a_strictly_sublinear_power_height_bound_is_analytic_and_has_zero_log_graph_mean_curvature_above_a_uniform_logarithmic_radius D flat normal rp ep (by norm_num:(5/8:ℝ)<1)
  obtain ⟨S,s1,sx,c,inc,fixed⟩:=inside_each_signed_parabolic_domain_an_arbitrarily_far_narrower_signed_domain_admits_a_global_continuous_same_leaf_extension_of_every_original_continuous_section lp sg tk X
  let W:=primarySignedAngularDomain S k
  let Y:ℂ→E3:=E ∘ c
  have cy:Continuous Y:=ce.comp_continuous c.continuous inc
  have land(t:ℂ):Y t∈range (fun w:complexUnitDisk=>V (w:ℂ)):=ran ▸ (all _ (inc t)).1
  have inU(z:ℂ)(zw:z∈W):z∈U:=fixed z zw ▸ inc z
  have yE(z:ℂ)(zw:z∈W):Y z=E z:=congrArg E (fixed z zw)
  have op:=primarySignedAngularDomain_open S k
  have eq(z:ℂ)(zw:z∈W):Y=ᶠ[𝓝 z] E:=by filter_upwards [op.mem_nhds zw] with t ht using yE t ht
  have field:=jet x xr nf (primarySignedAngularDomain_open L k) E ce (by
    intro z hz
    obtain ⟨m,p,ht⟩:=all z hz
    exact ⟨m,p,by change h z∈Ioc (0:ℝ) (ε*R*Real.exp ((5/8)*z.re));simpa only [show (5/8)*z.re=5*z.re/8 by ring] using ht⟩)
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have graph(z:ℂ)(zu:z∈U):E z=concentrationPlaneInclusion flat.1 (materialHorizontalLogProjection R z)+h z • n:=by
    have b:=(dec (E z)).symm
    rw [show concentrationPlaneProjection flat.1 (E z)=_ from (all z zu).2.1] at b
    exact b
  have height(z:ℂ)(zw:z∈W):ContDiffAt ℝ ∞ h z:=by
    have sm:=(field z (inU z zw) (sx.trans (primarySignedAngularDomain_real zw))).1.contDiffAt (n:=∞)
    have eh:(fun w=>inner ℝ (E w) n/R*R)=h:=funext fun w=>div_mul_cancel₀ _ rp.ne'
    exact eh ▸ sm.mul contDiffAt_const
  have space(z:ℂ)(zw:z∈W):ContDiffAt ℝ ∞ E z:=by
    have g: E=ᶠ[𝓝 z] (fun w=>concentrationPlaneInclusion flat.1 (materialHorizontalLogProjection R w)+h w • n):=by filter_upwards [(primarySignedAngularDomain_open L k).mem_nhds (inU z zw)] with w hw using graph w hw
    have pr:ContDiffAt ℝ ∞ (materialHorizontalLogProjection R) z:=by unfold materialHorizontalLogProjection; fun_prop
    exact ((((concentrationPlaneInclusion flat.1).contDiff.contDiffAt.comp z pr).add ((height z zw).smul contDiffAt_const))).congr_of_eventuallyEq g
  obtain ⟨A,B,α,β,aa,ab,abrep,cα,cβ,phys⟩:=every_embedded_harmonic_physical_disk_has_two_global_holomorphic_horizontal_coordinates_whose_sum_with_conjugation_is_its_actual_projection V P (D.atlas.leaf x) emb ran (fun z hz=>(geo z hz).1)
  have both(w:ℂ)(hw:w∈complexUnitDisk):A w=α (V w) ∧ B w=β (V w) ∧ P (V w)=A w+starRingEnd ℂ (B w):=by
    obtain ⟨a,b⟩:=abrep w hw
    have mem:V w∈D.atlas.leaf x:=ran ▸ ⟨(⟨w,hw⟩:complexUnitDisk),rfl⟩
    exact ⟨a,b,by rw [a,b];exact phys _ mem⟩
  obtain ⟨F,orientation,form⟩:=one_and_the_same_physical_horizontal_conjugate_component_has_the_exact_quadratic_slope_differential_everywhere_on_an_entire_connected_true_logarithmic_graph flat.1 V Y A B α β h rp emb geo aa ab both cy land W op (primarySignedAngularDomain_preconnected (zero_lt_one.trans_le s1) sg tk)
    (fun z hz=>⟨(space _ hz).congr_of_eventuallyEq (eq _ hz),(height _ hz).differentiableAt (by simp)⟩) (fun z hz=>(yE _ hz).trans (graph _ (inU _ hz)))
  refine ⟨S,s1,A,B,α,β,F,aa,ab,both,cα,cβ,orientation,?_⟩
  intro z hz
  have same:F ∘ E=ᶠ[𝓝 z] F ∘ Y:=by filter_upwards [eq z hz] with w h using congrArg F h.symm
  obtain ⟨dif,diff⟩:=form z hz
  exact ⟨inU _ hz,space _ hz,(height _ hz).differentiableAt (by simp),dif.congr_of_eventuallyEq same,fun w=>by rw [show fderiv ℝ (F ∘ E) z=fderiv ℝ (F ∘ Y) z from same.fderiv_eq];exact diff w⟩
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem for_any_chosen_physical_spiral_with_the_true_horizontal_differential_its_slope_and_normalized_horizontal_error_can_be_made_uniformly_small_and_the_turn_displacement_is_relative_to_the_actual_turn_height_gap
    {s:PaperSurface}{a₀:ℕ→ℝ}(D:RawEndLimit s a₀){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(nf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    {L S R k τ ε:ℝ}(lp:0<L)(sp:0<S)(rp:0<R)(ep:0<ε)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(period:Complex.exp ((k:ℂ)*I)=1)(E:ℂ→E3)(U₀:E3→ℂ):
    let P:=concentrationPlaneProjection flat.1
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=inner ℝ (E z) n
    let g(z:ℂ):=h z/R
    let p:=materialCartesianSlopeOfLogHeight h R
    let f:=U₀∘E
    ContinuousOn E U → (∀z∈U,E z∈D.atlas.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    CMLogSeparationPair (fun z=>g (z+k • I)) g U → CMLogSeparationPair (fun _=>0) g U →
    (∀z∈primarySignedAngularDomain S k,DifferentiableAt ℝ f z ∧ ∀v,fderiv ℝ f z v=horizontalGraphConjugateError (p z) (v*materialHorizontalLogProjection R z)) →
    ∃C>0,∀η>0,η≤1 → ∃Q≥(1:ℝ),∃b:ℂ,∀z∈primarySignedAngularDomain Q k,
      z∈U ∧ z∈primarySignedAngularDomain S k ∧ ‖p z‖≤η ∧
      ‖f z-b‖≤4*η^2*‖materialHorizontalLogProjection R z‖ ∧
      ‖f z-f (z+k • I)‖≤8*η*C*(h z-h (z+k • I)):=by
  intro P U h g p f ce all pair zero law
  obtain ⟨X₀,_,C,cp,slope⟩:=on_a_genuine_positive_sublinear_primary_spiral_and_its_full_turn_pair_the_actual_cartesian_slope_and_cartesian_turn_difference_have_uniform_three_quarters_radial_decay_with_no_jet_assumptions D flat normal xr nf lp rp ep sg tk period E ce all pair zero
  refine ⟨C,cp,?_⟩
  intro η ηp η1
  have limit:Tendsto (fun t:ℝ=>C*ε*Real.exp (-(3/8)*t)) atTop (𝓝 0):=by
    have high:Tendsto (fun t:ℝ=>(3/8:ℝ)*t) atTop atTop:=tendsto_id.const_mul_atTop (by norm_num)
    have low:=tendsto_neg_atTop_atBot.comp high
    simpa only [Function.comp_def,neg_mul,mul_zero] using (tendsto_const_nhds (x:=C*ε)).mul (Real.tendsto_exp_atBot.comp low)
  obtain ⟨B,bound⟩:=eventually_atTop.1 (limit.eventually_lt_const ηp)
  let X:=max (max X₀ (4*L)) B
  have x0:X₀≤X:=(le_max_left _ _).trans (le_max_left _ _)
  have xl:4*L≤X:=(le_max_right _ _).trans (le_max_left _ _)
  have xb:B≤X:=le_max_right _ _
  let d(z:ℂ):=C*(g z-g (z+k • I))/Real.exp z.re
  have both(z:ℂ)(zx:X<z.re)(side: -(z.re^2/(640*L^2))<τ*z.im)(t:ℝ)(t0:0≤t):
      ‖p (z+(t:ℂ))‖≤η*Real.exp (-(3/4)*t) ∧ ‖p (z+(t:ℂ))-p ((z+(t:ℂ))+k • I)‖≤d z*Real.exp (-(3/4)*t):=by
    have src:=slope z (x0.trans_lt zx) side t t0
    have eu:z.re^2/(640*L^2)≤z.re^2/(80*L^2):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [sq_nonneg L])
    have zu:z∈U:=(primarySignedAngularDomain_iff_signed_bound lp sg tk z).mpr ⟨xl.trans_lt zx,by linarith⟩
    have gh:g z≤ε*Real.exp (5*z.re/8):=by
      apply (div_le_iff₀ rp).mpr
      exact (all z zu).2.2.2.trans_eq (by ring)
    have eq:C*(ε*Real.exp (5*z.re/8))/Real.exp z.re=C*ε*Real.exp (-(3/8)*z.re):=by
      have ex:-(3/8)*z.re=5*z.re/8-z.re:=by ring
      rw [ex,Real.exp_sub]; ring
    have init:C*g z/Real.exp z.re≤η:=by
      apply le_trans (b:=C*(ε*Real.exp (5*z.re/8))/Real.exp z.re)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gh cp.le) (Real.exp_pos _).le
      · rw [eq];exact (bound _ (xb.trans zx.le)).le
    exact ⟨src.1.trans (mul_le_mul_of_nonneg_right init (Real.exp_pos _).le),src.2⟩
  obtain ⟨T₁,t1,b,_,nb⟩:=on_a_deep_signed_spiral_the_exact_horizontal_correction_and_three_quarters_slope_decay_give_one_global_normalization_with_uniform_relative_quadratic_error (R:=R) lp sp sg tk X f p (fun _=>η) law (fun z zx side t t0=>(both z zx side t t0).1)
  obtain ⟨T₂,t2,eb⟩:=on_the_whole_deep_signed_spiral_the_actual_one_turn_horizontal_displacement_is_at_most_eight_times_radius_times_initial_sheet_slope_budget_times_initial_turn_slope_budget (R:=R) lp sp sg tk period X f p (fun _=>η) d (fun _ _=>⟨ηp.le,η1⟩) law both
  let Q:=max (max (max T₁ T₂) (max S (4*L))) (|X|+1)
  have lQ:4*L≤Q:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have sQ:S≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have tQ:T₁≤Q:=(le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have uQ:T₂≤Q:=(le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have q1:1≤Q:=t1.trans tQ
  refine ⟨Q,q1,b,?_⟩
  intro z hz
  obtain ⟨zr,zi⟩:=(primarySignedAngularDomain_iff_signed_bound (zero_lt_one.trans_le q1) sg tk z).mp hz
  have side: -(z.re^2/(640*L^2))<τ*z.im:=by
    have e:z.re^2/(80*Q^2)≤z.re^2/(640*L^2):=by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith only [(sq_le_sq₀ (by positivity : 0≤4*L) (zero_le_one.trans q1)).mpr lQ,sq_nonneg L]
    linarith
  have zx:X<z.re:=by linarith only [show |X|+1≤Q from le_max_right _ _,le_abs_self X,zr,q1]
  have p0:= (both z zx side 0 le_rfl).1
  have id:8*η*d z*‖materialHorizontalLogProjection R z‖=8*η*C*(h z-h (z+k • I)):=by
    simp only [d,g,materialHorizontalLogProjection,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    field_simp [rp.ne',(Real.exp_pos z.re).ne']
  exact ⟨primarySignedAngularDomain_antitone lp (by linarith only [lp,lQ]) sg tk hz,primarySignedAngularDomain_antitone sp sQ sg tk hz,by simpa using p0,
    nb z (primarySignedAngularDomain_antitone (zero_lt_one.trans_le t1) tQ sg tk hz),(eb z (primarySignedAngularDomain_antitone (zero_lt_one.trans_le t2) uQ sg tk hz)).trans_eq id⟩
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem a_true_ordered_sublinear_spiral_of_an_embedded_harmonic_disk_has_a_global_holomorphic_horizontal_coordinate_and_a_single_deep_region_paying_any_prescribed_small_slope_and_relative_turn_budget
    {s:PaperSurface}{a₀:ℕ→ℝ}(D:RawEndLimit s a₀){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(nf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    {L R k ε:ℝ}(lp:0<L)(rp:0<R)(ep:0<ε)(kn:k≠0)(period:Complex.exp ((k:ℂ)*I)=1)(V E:ℂ→E3)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>V (w:ℂ)))
    (ran:range (fun w:complexUnitDisk=>V (w:ℂ))=D.atlas.leaf x)
    (geo:∀w∈complexUnitDisk,HarmonicAt V w ∧ (inner ℝ (fderiv ℝ V w 1) (fderiv ℝ V w I)=0 ∧ ‖fderiv ℝ V w 1‖=‖fderiv ℝ V w I‖) ∧ Injective (fderiv ℝ V w)):
    let P:=concentrationPlaneProjection flat.1
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=inner ℝ (E z) n
    let g(z:ℂ):=h z/R
    let p:=materialCartesianSlopeOfLogHeight h R
    ContinuousOn E U → (∀z∈U,E z∈D.atlas.leaf x ∧ P (E z)=materialHorizontalLogProjection R z ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    CMLogSeparationPair (fun z=>g (z+k • I)) g U → CMLogSeparationPair (fun _=>0) g U →
    ∃(W:ℂ→ℂ)(U₀:E3→ℂ)(Q:ℝ),1≤Q ∧ ∃(b:ℂ)(η C:ℝ),0<η ∧ 0<C ∧ η≤1/8 ∧ 128*C*η^2≤1 ∧ AnalyticOnNhd ℂ W complexUnitDisk ∧
      ((∀w∈complexUnitDisk,W w=P (V w)-U₀ (V w)) ∨ ∀w∈complexUnitDisk,starRingEnd ℂ (W w)=P (V w)-U₀ (V w)) ∧
      ∀z∈primarySignedAngularDomain Q k,z∈U ∧ ContDiffAt ℝ ∞ E z ∧ DifferentiableAt ℝ h z ∧ ‖p z‖≤η ∧ ‖b-U₀ (E z)‖≤‖materialHorizontalLogProjection R z‖/16 ∧
      DifferentiableAt ℝ (U₀∘E) z ∧ (∀v,fderiv ℝ (U₀∘E) z v=horizontalGraphConjugateError (p z) (v*materialHorizontalLogProjection R z)) ∧
      h (z+k • I)<h z ∧ ‖U₀ (E (z+k • I))-U₀ (E z)‖≤8*η*C*(h z-h (z+k • I)):=by
  intro P U h g p ce all pair zero
  obtain ⟨τ,sg,tk⟩:∃τ:ℝ,(τ=1 ∨ τ= -1) ∧ 0<τ/k:=by
    rcases lt_or_gt_of_ne kn with h|h
    · exact ⟨-1,Or.inr rfl,div_pos_of_neg_of_neg (by norm_num) h⟩
    · exact ⟨1,Or.inl rfl,div_pos zero_lt_one h⟩
  obtain ⟨S,s1,A,B,α,β,F,aa,ab,decomp,_,_,orient,field⟩:=on_any_true_primary_sublinear_spiral_of_a_given_embedded_harmonic_disk_one_fixed_global_horizontal_component_satisfies_its_exact_quadratic_slope_correction_law_throughout_a_deep_signed_domain D flat normal xr nf lp rp ep sg tk V E emb ran geo ce all
  obtain ⟨C,cp,small⟩:=for_any_chosen_physical_spiral_with_the_true_horizontal_differential_its_slope_and_normalized_horizontal_error_can_be_made_uniformly_small_and_the_turn_displacement_is_relative_to_the_actual_turn_height_gap D flat normal xr nf lp (zero_lt_one.trans_le s1) rp ep sg tk period E F ce all pair zero (fun z hz=>⟨(field z hz).2.2.2.1,(field z hz).2.2.2.2⟩)
  let η:ℝ:=min (1/8) (1/(128*C+1))
  have ηp:0<η:=lt_min (by norm_num) (by positivity)
  have η8:η≤1/8:=min_le_left _ _
  have η1:η≤1:=η8.trans (by norm_num)
  have pay:128*C*η^2≤1:=by
    have e:η*(128*C+1)≤1:=(le_div_iff₀ (by positivity : 0<128*C+1)).mp (min_le_right _ _)
    calc
      128*C*η^2≤128*C*η:=mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg ηp.le (sub_nonneg.mpr η1)]) (by positivity)
      _≤1:=by nlinarith only [e,ηp]
  obtain ⟨Q,q1,b,paid⟩:=small η ηp η1
  have choice:∃W:ℂ→ℂ,AnalyticOnNhd ℂ W complexUnitDisk ∧ ((∀w∈complexUnitDisk,W w=P (V w)-F (V w)) ∨ ∀w∈complexUnitDisk,starRingEnd ℂ (W w)=P (V w)-F (V w)):=by
    rcases orient with left|right
    · refine ⟨B,ab,Or.inr ?_⟩
      intro w hw
      obtain ⟨eqA,_,proj⟩:=decomp w hw
      rw [proj,left,←eqA];abel
    · refine ⟨A,aa,Or.inl ?_⟩
      intro w hw
      obtain ⟨_,eqB,proj⟩:=decomp w hw
      rw [proj,right,eqB];simp
  obtain ⟨W,aw,ori⟩:=choice
  refine ⟨W,F,Q,q1,b,η,C,ηp,cp,η8,pay,aw,ori,?_⟩
  intro z hz
  obtain ⟨zu,zs,sl,bn,tn⟩:=paid z hz
  obtain ⟨_,sm,dh,df,law⟩:=field z zs
  have height:h (z+k • I)<h z:=(div_lt_div_iff_of_pos_right rp).mp (pair.ordered z zu)
  have factor:4*η^2≤1/16:=by nlinarith only [(sq_le_sq₀ ηp.le (by norm_num : 0≤(1/8:ℝ))).mpr η8]
  refine ⟨zu,sm,dh,sl,?_,df,law,height,?_⟩
  · rw [norm_sub_rev]
    exact bn.trans ((mul_le_mul_of_nonneg_right factor (norm_nonneg _)).trans_eq (by ring))
  · rw [norm_sub_rev];exact tn
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem every_true_square_root_height_radial_family_on_one_nonflat_primary_leaf_has_joint_lifts_over_quadratic_angular_windows_with_five_eighths_height_growth
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀{R ε:ℝ},B<R → ε∈Ioo (0:ℝ) d → ∀N:ℕ,0<N → ∀{T:Type*}[TopologicalSpace T],
      ∀p:C(T,E3),∀u θ:C(T,ℝ),(∀t,p t∈D.atlas.leaf x ∧ L*N≤u t ∧ |θ t|≤(N:ℝ)^2/5 ∧
        ‖P (p t)‖=R*Real.exp (u t) ∧ h (p t)∈Ioc (0:ℝ) (ε*R*Real.exp (u t/2))) →
      ∃F:C(T,E3),(∀t,θ t=0 → F t=p t) ∧ ∀t,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp ((θ t:ℂ)*I)*P (p t) ∧
        h (F t)∈Ioc (0:ℝ) (ε*R*Real.exp (5*u t/8)):=by
  intro P h
  let C:=minimalGraphSeparationHarnackConstant
  have c1:1≤C:=sector_harnack_constant_one_le
  obtain ⟨A,a1,B,bp,d,dp,step⟩:=through_every_moving_family_of_marks_on_one_true_nonflat_primary_leaf_one_can_lift_logarithmic_angular_displacements_up_to_N_times_J_over_five_with_height_at_most_one_harnack_factor_per_step D flat normal
  obtain ⟨L,lp,cost⟩:=for_any_two_universal_growth_factors_a_linear_log_radius_absorbs_all_iterated_disk_costs_and_keeps_actual_height_below_the_five_eighths_physical_power a1 c1
  refine ⟨L,lp,B,bp,d,dp,?_⟩
  intro x xr nf R ε big low N np T _ p u θ dat
  have rp:0<R:=bp.trans big
  have er:0<ε*R:=mul_pos low.1 rp
  have cn:0≤C^N:=pow_nonneg (zero_le_one.trans c1) _
  have an:0≤A^N:=pow_nonneg (zero_le_one.trans a1) _
  obtain ⟨F,center,more⟩:=step x xr nf N N np np p θ (fun t=>by simpa only [pow_two] using (dat t).2.2.1) (by
    intro t
    obtain ⟨mem,ul,_,rad,hp,ub⟩:=dat t
    obtain ⟨un,ac,_⟩:=cost N (u t) ul
    have eq:Real.exp (-(N:ℝ))*‖P (p t)‖=R*Real.exp (u t-(N:ℝ)):=by rw [rad,←mul_left_comm,←Real.exp_add];congr 2;ring
    have ex:=Real.one_le_exp_iff.mpr (sub_nonneg.mpr un)
    refine ⟨mem,eq ▸ big.trans_le (le_mul_of_one_le_right rp.le ex),hp,?_⟩
    rw [eq]
    calc
      A^N*(C^N*h (p t)) ≤ A^N*(C^N*(ε*R*Real.exp (u t/2))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ub cn) an
      _ = (ε*R)*(A^N*(C^N*Real.exp (u t/2))):=by ring
      _ ≤ (ε*R)*Real.exp (u t-N):=mul_le_mul_of_nonneg_left ac er.le
      _ < d*(R*Real.exp (u t-N)):=by rw [mul_assoc];exact mul_lt_mul_of_pos_right low.2 (mul_pos rp (Real.exp_pos _)))
  refine ⟨F,center,?_⟩
  intro t
  obtain ⟨m,pr,hp,ub⟩:=more t
  refine ⟨m,pr,hp,ub.trans ?_⟩
  calc
    C^N*h (p t) ≤ C^N*(ε*R*Real.exp (u t/2)):=mul_le_mul_of_nonneg_left (dat t).2.2.2.2.2 cn
    _ = (ε*R)*(C^N*Real.exp (u t/2)):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (cost N (u t) (dat t).2.1).2.2 er.le
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]{s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|):
    ∃B>0,∃d>0,∀y∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) → ∀f g:C(T,E3),
      (∀t,f t∈D.atlas.leaf y) → (∀t,g t∈D.atlas.leaf y) →
      (∀t,B<‖f t‖ ∧ |inner ℝ (f t) n|<d*‖f t‖) →
      (∀t,P (f t)=P (g t)) → ∀t₀,f t₀=g t₀ → ∀t,f t=g t := by
  obtain ⟨B,bp,d,dp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  refine ⟨B,bp,d,dp,?_⟩
  intro y yr nf f g fl gl shallow proj t₀ start
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr nf
  let M:=IntrinsicBlowdownLeaf D.atlas y
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer yr (fun q hq=>D.regular q hq.2) D.hits N nc nu no single
  let V:Set M:={q | B<‖X q‖ ∧ |inner ℝ (X q) n|<d*‖X q‖}
  have loc:IsLocalHomeomorphOn (fun q:M=>P (X q)) V:=by
    apply D.atlas.intrinsic_transverse_projection_locally_homeomorphic yr
    intro q qv v vt kill
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|inner ℝ u n|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have hi:=quarter (X q) (D.atlas.leaf_subset_regular yr q.mem_leaf) qv.1 qv.2 v vt
    have uz:‖u‖=0:=by linarith only [lo,show |inner ℝ u n|≤‖u‖/4 from hi,norm_nonneg u]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp uz)
  let f':C(T,M):=⟨fun t=>⟨f t,fl t⟩,emb.continuous_iff.mpr f.continuous⟩
  let g':C(T,M):=⟨fun t=>⟨g t,gl t⟩,emb.continuous_iff.mpr g.continuous⟩
  exact fun t=>congrArg X (one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space _ loc f' g' shallow proj t₀ (IntrinsicBlowdownLeaf.ext start) t)
end

section
set_option maxHeartbeats 1200000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem every_genuine_square_root_shallow_radial_ray_on_a_nonflat_primary_leaf_extends_on_one_whole_open_two_sided_quadratic_angular_horn_with_unique_physical_vertical_continuations
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀{R ε:ℝ},B<R → ε∈Ioo (0:ℝ) d → ∀p:C(ℝ,E3),
      (∀u:ℝ,0<u → p u∈D.atlas.leaf x ∧ P (p u)=(Real.exp u:ℂ)*(R:ℂ) ∧ h (p u)∈Ioc (0:ℝ) (ε*R*Real.exp (u/2))) →
      ∃F:ℂ→E3,ContinuousOn F (primaryQuadraticAngularHorn L) ∧
      ∀z∈primaryQuadraticAngularHorn L,F z∈D.atlas.leaf x ∧ P (F z)=Complex.exp z*(R:ℂ) ∧
        h (F z)∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8)) ∧
        ∀g:C(unitInterval,E3),g 0=p z.re →
          (∀t,g t∈D.atlas.leaf x ∧ P (g t)=Complex.exp (⟨z.re,t.val*z.im⟩:ℂ)*(R:ℂ)) → g 1=F z:=by
  intro P h
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨L,lp,S,sp,δ,δp,build⟩:=every_true_square_root_height_radial_family_on_one_nonflat_primary_leaf_has_joint_lifts_over_quadratic_angular_windows_with_five_eighths_height_growth D flat normal
  obtain ⟨B,bp,κ,κp,uniq⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=unitInterval) D flat normal P split
  refine ⟨L,lp,max S B,sp.trans_le (le_max_left _ _),min δ κ,lt_min δp κp,?_⟩
  intro x xr nf R ε big low p marks
  have rp:0<R:=sp.trans ((le_max_left _ _).trans_lt big)
  have ep:=low.1
  let U:=primaryAngularWindow L
  have make(j:ℕ):∃F:C(U j,E3),(∀t:U j,t.val.im=0 → F t=p t.val.re) ∧
      ∀t:U j,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp t.val*(R:ℂ) ∧
        h (F t)∈Ioc (0:ℝ) (ε*R*Real.exp (5*t.val.re/8)):=by
    let u:C(U j,ℝ):=⟨fun t=>t.val.re,Complex.continuous_re.comp continuous_subtype_val⟩
    let θ:C(U j,ℝ):=⟨fun t=>t.val.im,Complex.continuous_im.comp continuous_subtype_val⟩
    obtain ⟨F,center,all⟩:=build x xr nf ((le_max_left _ _).trans_lt big) ⟨ep,low.2.trans_le (min_le_left _ _)⟩ (j+1) (Nat.succ_pos _) (p.comp u) u θ (by
      intro t
      obtain ⟨zx,zy⟩:=t.property
      have pos:0<u t:=(mul_pos (zero_lt_one.trans_le lp) (by positivity : 0<((j+1:ℕ):ℝ))).trans zx
      obtain ⟨mem,pr,hb⟩:=marks _ pos
      refine ⟨mem,zx.le,zy.le,?_,hb⟩
      change ‖P (p (u t))‖=_
      rw [pr,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg rp.le,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm])
    refine ⟨F,center,?_⟩
    intro t
    obtain ⟨zx,_⟩:=t.property
    have pos:0<t.val.re:=(mul_pos (zero_lt_one.trans_le lp) (by positivity : 0<((j+1:ℕ):ℝ))).trans zx
    obtain ⟨mem,proj,bnd⟩:=all t
    refine ⟨mem,?_,bnd⟩
    rw [proj]
    change Complex.exp ((t.val.im:ℂ)*I)*P (p t.val.re)=_
    rw [(marks _ pos).2.1,Complex.ofReal_exp,←mul_assoc,←Complex.exp_add,add_comm,Complex.re_add_im]
  choose f start info using make
  let atAngle(z:ℂ)(t:unitInterval):ℂ:=⟨z.re,t.val*z.im⟩
  have pathC(z:ℂ):Continuous (atAngle z):=by
    rw [show atAngle z=(fun t:unitInterval=>(z.re:ℂ)+((t.val*z.im:ℝ):ℂ)*I) by funext t;apply Complex.ext <;> simp [atAngle]]
    fun_prop
  have compat(j:ℕ){z:ℂ}(hz:z∈U j):∀g:C(unitInterval,E3),g 0=p z.re →
    (∀t,g t∈D.atlas.leaf x ∧ P (g t)=Complex.exp (atAngle z t)*(R:ℂ)) → g 1=f j ⟨z,hz⟩:=by
    intro g g0 trace
    have inU(t:unitInterval):atAngle z t∈U j:=by
      refine ⟨hz.1,lt_of_le_of_lt ?_ hz.2⟩
      change |t.val*z.im|≤|z.im|
      rw [abs_mul,abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_left (abs_nonneg _) t.property.2
    let traj:unitInterval→U j:=fun t=>⟨atAngle z t,inU t⟩
    have ct:Continuous traj:=Continuous.subtype_mk (pathC z) _
    let G:C(unitInterval,E3):=(f j).comp ⟨traj,ct⟩
    have ginit:G 0=g 0:=(start j (traj 0) (by simp [traj,atAngle])).trans g0.symm
    have cr(t:unitInterval):B<‖G t‖ ∧ |h (G t)|<κ*‖G t‖:=by
      have zx:0<z.re:=(mul_pos (zero_lt_one.trans_le lp) (by positivity : 0<((j+1:ℕ):ℝ))).trans hz.1
      obtain ⟨_,proj,ps,ht⟩:=info j (traj t)
      have nr:‖P (G t)‖=R*Real.exp z.re:=by change ‖P (f j (traj t))‖=_;rw [proj,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le,mul_comm]
      have wide:R*Real.exp z.re≤‖G t‖:=nr ▸ pn _
      refine ⟨((le_max_right _ _).trans_lt big).trans_le ((le_mul_of_one_le_right rp.le (Real.one_le_exp zx.le)).trans wide),?_⟩
      rw [abs_of_pos (show 0<h (G t) from ps)]
      apply lt_of_le_of_lt ht
      change ε*R*Real.exp (5*z.re/8)<κ*‖G t‖
      calc
        _ ≤ ε*(R*Real.exp z.re):=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg ep.le rp.le)
        _ < κ*(R*Real.exp z.re):=mul_lt_mul_of_pos_right (low.2.trans_le (min_le_right _ _)) (mul_pos rp (Real.exp_pos _))
        _ ≤ _:=mul_le_mul_of_nonneg_left wide κp.le
    have eq:=uniq x xr nf G g (fun t=>(info j (traj t)).1) (fun t=>(trace t).1) cr (fun t=>(info j (traj t)).2.1.trans (trace t).2.symm) 0 ginit 1
    have endt:traj 1=⟨z,hz⟩:=Subtype.ext (Complex.ext rfl (one_mul _))
    change f j (traj 1)=g 1 at eq
    rwa [endt,eq_comm] at eq
  have same(i j:ℕ)(z:ℂ)(hi:z∈U i)(hj:z∈U j):f i ⟨z,hi⟩=f j ⟨z,hj⟩:=by
    let lift(t:unitInterval):U i:=⟨atAngle z t,hi.1,by
      change |t.val*z.im|<_
      rw [abs_mul,abs_of_nonneg t.property.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans_lt hi.2⟩
    have ct:Continuous lift:=Continuous.subtype_mk (pathC z) _
    let g:C(unitInterval,E3):=(f i).comp ⟨lift,ct⟩
    have eq:=compat j hj g (start i (lift 0) (by simp [lift,atAngle])) (fun t=>⟨(info i (lift t)).1,(info i (lift t)).2.1⟩)
    change f i (lift 1)=_ at eq
    rwa [show lift 1=⟨z,hi⟩ from Subtype.ext (Complex.ext rfl (one_mul _))] at eq
  obtain ⟨F,cont,atF⟩:=compatible_continuous_sections_on_quadratic_angular_windows_starting_at_linear_logarithmic_thresholds_glue_over_one_whole_quadratic_horn (zero_lt_one.trans_le lp) x f same
  refine ⟨F,cont,?_⟩
  intro z hz
  obtain ⟨j,hj⟩:=quadratic_angular_horn_is_covered_by_linear_starting_windows (zero_lt_one.trans_le lp) hz
  rw [atF j z hj]
  exact ⟨(info j _).1,(info j _).2.1,(info j _).2.2,compat j hj⟩
end

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.every_genuine_square_root_shallow_radial_ray_on_a_nonflat_primary_leaf_extends_on_one_whole_open_two_sided_quadratic_angular_horn_with_unique_physical_vertical_continuations
