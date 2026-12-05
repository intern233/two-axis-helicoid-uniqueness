import TwoAxisHelicoid.PaperRecenteredHarnackAndGrowthOnLogarithmicDisks
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit

section
set_option maxHeartbeats 1200000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_fixed_sufficiently_shallow_nonflat_primary_seed_carries_an_infinite_chain_of_genuine_same_leaf_logarithmic_patches_with_exact_radial_centers_and_square_root_height_growth
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    ∃L:ℝ,0<L ∧ ∀V:ℝ,0<V → ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬D.flatPlane n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℕ→ℂ→E3,G 0 0=y ∧ (∀j,G (j+1) 0=G j (L:ℂ)) ∧
        ∀j,ContinuousOn (G j) (closedBall 0 (L+V)) ∧
          ∀z∈closedBall (0:ℂ) (L+V),G j z∈D.leaf y ∧
            P (G j z)=Complex.exp z*Complex.exp ((j:ℂ)*(L:ℂ))*P y ∧
            inner ℝ (G j z) n∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*(Real.exp (L/2))^j*inner ℝ y n) := by
  classical
  intro P
  obtain ⟨L,lp,scale⟩:=there_is_a_fixed_positive_radial_logarithmic_step_whose_actual_exterior_primary_patch_from_every_sufficiently_shallow_nonflat_seed_improves_relative_height_and_retains_any_prescribed_angular_margin D flat normal
  refine ⟨L,lp,?_⟩
  intro V vp
  obtain ⟨B,bp,d,dp,chart⟩:=scale V vp
  refine ⟨B,bp,d,dp,?_⟩
  intro y yr far nf hy
  let h:=fun v:E3=>inner ℝ v n
  let K:Set ℂ:=closedBall 0 (L+V)
  have mark:(L:ℂ)∈K:=by rw [show K=closedBall (0:ℂ) (L+V) from rfl,mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg lp.le];linarith
  let S: Set E3:={q | q∈D.leaf y ∧ B<‖P q‖ ∧ h q∈Ioo (0:ℝ) (d*‖P q‖)}
  have root:y∈S:=⟨D.mem_leaf_self _,far,hy⟩
  have nfq(q:E3)(ql:q∈D.leaf y):¬D.flatPlane n (h q):=by
    intro fq
    by_cases e:h y=h q
    · apply nf
      change D.flatPlane n (h y)
      rwa [e]
    · rcases D.height_order fq yr e with up|dn
      · exact (lt_irrefl (h q)) (up q ql)
      · exact (lt_irrefl (h q)) (dn q ql)
  have supply(q:S):∃F:ℂ→E3,F 0=q.val ∧ ContinuousOn F K ∧
      (∀z∈K,F z∈D.leaf y ∧ P (F z)=Complex.exp z*P q.val ∧ h (F z)∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*h q.val)) ∧
      h (F (L:ℂ)) ≤ Real.exp (L/2)*h q.val := by
    have eq:D.leaf q.val=D.leaf y:=(D.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.mem_leaf_self _) q.property.1
    obtain ⟨F,center,cont,all,gain⟩:=chart q.val (D.leaf_subset_regular yr q.property.1) q.property.2.1 (nfq _ q.property.1) q.property.2.2
    exact ⟨F,center,cont,fun z hz=>⟨eq ▸ (all z hz).1,(all z hz).2⟩,gain⟩
  choose F center cont all gain using supply
  have next(q:S):F q (L:ℂ)∈S:=by
    obtain ⟨leaf,proj,pos,_⟩:=all q (L:ℂ) mark
    have rad:‖P (F q (L:ℂ))‖=Real.exp L*‖P q.val‖:=by rw [proj,norm_mul,Complex.norm_exp,Complex.ofReal_re]
    have larger:‖P q.val‖≤‖P (F q (L:ℂ))‖:=by rw [rad];exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr lp.le)
    refine ⟨leaf,q.property.2.1.trans_le larger,pos,(gain q).trans_lt ?_⟩
    rw [rad]
    have e:=mul_lt_mul_of_pos_left q.property.2.2.2 (Real.exp_pos (L/2))
    exact e.trans_le (by
      calc Real.exp (L/2)*(d*‖P q.val‖) ≤ Real.exp L*(d*‖P q.val‖) :=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg dp.le (norm_nonneg _))
           _ = _ :=by ring)
  let q:ℕ→S:=Nat.rec ⟨y,root⟩ (fun _ p=>⟨F p (L:ℂ),next p⟩)
  have project(j:ℕ):P (q j).val=Complex.exp ((j:ℂ)*(L:ℂ))*P y:=by
    induction j with
    | zero=>simp [q]
    | succ j ih=>
      change P (F (q j) (L:ℂ))=_
      rw [(all _ _ mark).2.1,ih,Nat.cast_succ,add_mul,one_mul,Complex.exp_add]
      ring
  have height(j:ℕ):h (q j).val≤(Real.exp (L/2))^j*h y:=by
    induction j with
    | zero=>simp [q]
    | succ j ih=>
      exact (gain (q j)).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq (by rw [pow_succ];ring))
  refine ⟨fun j=>F (q j),center _,fun j=>center _,?_⟩
  intro j
  refine ⟨cont _,?_⟩
  intro z zk
  obtain ⟨leaf,proj,pos,upper⟩:=all (q j) z zk
  refine ⟨leaf,by rw [proj,project];ring,pos,?_⟩
  exact upper.trans ((mul_le_mul_of_nonneg_left (height j) (by positivity)).trans_eq (by ring))
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem every_true_square_root_height_radial_family_on_one_nonflat_primary_leaf_has_joint_lifts_over_quadratic_angular_windows_with_five_eighths_height_growth
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
      ∀{R ε:ℝ},B<R → ε∈Ioo (0:ℝ) d → ∀N:ℕ,0<N → ∀{T:Type*}[TopologicalSpace T],
      ∀p:C(T,E3),∀u θ:C(T,ℝ),(∀t,p t∈D.leaf x ∧ L*N≤u t ∧ |θ t|≤(N:ℝ)^2/5 ∧
        ‖P (p t)‖=R*Real.exp (u t) ∧ h (p t)∈Ioc (0:ℝ) (ε*R*Real.exp (u t/2))) →
      ∃F:C(T,E3),(∀t,θ t=0 → F t=p t) ∧ ∀t,F t∈D.leaf x ∧ P (F t)=Complex.exp ((θ t:ℂ)*I)*P (p t) ∧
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
set_option maxHeartbeats 1500000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem at_all_exterior_radii_the_logarithmic_patches_of_one_fixed_sufficiently_shallow_primary_seed_match_on_their_whole_shared_angular_edges
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    ∃L:ℝ,0<L ∧ ∀V:ℝ,0<V → ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬D.flatPlane n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℕ→ℂ→E3,G 0 0=y ∧ (∀j,∀v∈Icc (-V) V,G j ((L:ℂ)+(v:ℂ)*I)=G (j+1) ((v:ℂ)*I)) ∧
        ∀j,ContinuousOn (G j) (closedBall 0 (L+V)) ∧
          ∀z∈closedBall (0:ℂ) (L+V),G j z∈D.leaf y ∧
            P (G j z)=Complex.exp z*Complex.exp ((j:ℂ)*(L:ℂ))*P y ∧
            inner ℝ (G j z) n∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*(Real.exp (L/2))^j*inner ℝ y n) := by
  intro P
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨L,lp,build⟩:=every_fixed_sufficiently_shallow_nonflat_primary_seed_carries_an_infinite_chain_of_genuine_same_leaf_logarithmic_patches_with_exact_radial_centers_and_square_root_height_growth D flat normal
  refine ⟨L,lp,?_⟩
  intro V vp
  let J:=Icc (-V) V
  let zero:J:=⟨0,(neg_nonpos.mpr vp.le),vp.le⟩
  let _ :Nonempty J:=⟨zero⟩
  let _ :PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨S,_,κ,κp,agree⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=J) D flat normal P split
  obtain ⟨R,rp,d,dp,draw⟩:=build V vp
  let H:=minimalGraphSeparationHarnackConstant^2*Real.exp (V/4)
  have hp:0<H:=mul_pos (sq_pos_of_pos (zero_lt_one.trans_le sector_harnack_constant_one_le)) (Real.exp_pos _)
  refine ⟨max R S,rp.trans_le (le_max_left _ _),min d (κ/H),lt_min dp (div_pos κp hp),?_⟩
  intro y yr far nf hy
  obtain ⟨G,gy,centers,fields⟩:=draw y yr ((le_max_left _ _).trans_lt far) nf ⟨hy.1,hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩
  have small:H*inner ℝ y n<κ*‖P y‖:=by
    have initial:=hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg (P y)))
    rw [show (κ/H)*‖P y‖=(κ*‖P y‖)/H by ring] at initial
    simpa only [mul_comm H] using (lt_div_iff₀ hp).mp initial
  refine ⟨G,gy,?_,fields⟩
  intro j v hv
  let b:J→ℂ:=fun i=>(i.val:ℂ)*I
  let c:J→ℂ:=fun i=>(L:ℂ)+b i
  let K:=closedBall (0:ℂ) (L+V)
  have nb(i:J):‖b i‖≤V:=by
    change ‖(i.val:ℂ)*I‖≤V
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr i.property
  have bk(i:J):b i∈K:=by apply mem_closedBall.mpr;rw [dist_zero_right];exact (nb i).trans (le_add_of_nonneg_left lp.le)
  have ck(i:J):c i∈K:=by
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real,Real.norm_of_nonneg lp.le]) (nb i))
  have cb:Continuous b:=(Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
  have cc:Continuous c:=continuous_const.add cb
  let f:C(J,E3):=⟨fun i=>G (j+1) (b i),((fields (j+1)).1.comp_continuous cb bk)⟩
  let g:C(J,E3):=⟨fun i=>G j (c i),((fields j).1.comp_continuous cc ck)⟩
  have leaf₁(i:J):f i∈D.leaf y:=((fields _).2 _ (bk i)).1
  have leaf₂(i:J):g i∈D.leaf y:=((fields _).2 _ (ck i)).1
  have p₁(i:J):P (f i)=Complex.exp (b i)*Complex.exp (((j+1:ℕ):ℂ)*(L:ℂ))*P y:=((fields _).2 _ (bk i)).2.1
  have equal(i:J):P (f i)=P (g i):=by
    rw [p₁,show P (g i)=_ from ((fields j).2 _ (ck i)).2.1]
    simp only [c,Complex.exp_add,Nat.cast_succ,add_mul,one_mul]
    ring
  have normp(i:J):‖P (f i)‖=(Real.exp L)^(j+1)*‖P y‖:=by
    rw [p₁,norm_mul,norm_mul,Complex.norm_exp]
    have im:(b i).re=0:=by simp [b,Complex.mul_re]
    rw [im,Real.exp_zero,one_mul,Complex.exp_nat_mul,norm_pow,Complex.norm_exp,Complex.ofReal_re]
  have cone(i:J):S<‖f i‖ ∧ |inner ℝ (f i) n|<κ*‖f i‖:=by
    have normlb:‖P y‖≤‖P (f i)‖:=by rw [normp];exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (Real.one_le_exp_iff.mpr lp.le))
    obtain ⟨pos,up⟩:=((fields _).2 _ (bk i)).2.2
    have cmp:minimalGraphSeparationHarnackConstant^2*Real.exp (‖b i‖/4) ≤ H:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (nb i) (by norm_num))) (sq_nonneg _)
    have powers:(Real.exp (L/2))^(j+1)≤(Real.exp L)^(j+1):=pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (half_le_self lp.le)) _
    have pp:=pow_pos (Real.exp_pos L) (j+1)
    refine ⟨((le_max_right _ _).trans_lt far).trans_le (normlb.trans (pn _)),?_⟩
    rw [abs_of_pos (show 0< inner ℝ (f i) n from pos)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pn (f i)) κp.le)
    rw [normp]
    calc inner ℝ (f i) n ≤ _ := up
         _ ≤ H*(Real.exp L)^(j+1)*inner ℝ y n :=mul_le_mul_of_nonneg_right (mul_le_mul cmp powers (by positivity) hp.le) hy.1.le
         _ = (H*inner ℝ y n)*(Real.exp L)^(j+1) :=by ring
         _ < (κ*‖P y‖)*(Real.exp L)^(j+1) :=mul_lt_mul_of_pos_right small pp
         _ = _ :=by ring
  have start:f zero=g zero:=by
    simpa [f,g,b,c,zero] using centers j
  exact (agree y yr nf f g leaf₁ leaf₂ cone equal zero start ⟨v,hv⟩).symm
end

section
set_option maxHeartbeats 1200000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem every_genuine_square_root_shallow_radial_ray_on_a_nonflat_primary_leaf_extends_on_one_whole_open_two_sided_quadratic_angular_horn_with_unique_physical_vertical_continuations
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
      ∀{R ε:ℝ},B<R → ε∈Ioo (0:ℝ) d → ∀p:C(ℝ,E3),
      (∀u:ℝ,0<u → p u∈D.leaf x ∧ P (p u)=(Real.exp u:ℂ)*(R:ℂ) ∧ h (p u)∈Ioc (0:ℝ) (ε*R*Real.exp (u/2))) →
      ∃F:ℂ→E3,ContinuousOn F (primaryQuadraticAngularHorn L) ∧
      ∀z∈primaryQuadraticAngularHorn L,F z∈D.leaf x ∧ P (F z)=Complex.exp z*(R:ℂ) ∧
        h (F z)∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8)) ∧
        ∀g:C(unitInterval,E3),g 0=p z.re →
          (∀t,g t∈D.leaf x ∧ P (g t)=Complex.exp (⟨z.re,t.val*z.im⟩:ℂ)*(R:ℂ)) → g 1=F z:=by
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
      ∀t:U j,F t∈D.leaf x ∧ P (F t)=Complex.exp t.val*(R:ℂ) ∧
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
    (∀t,g t∈D.leaf x ∧ P (g t)=Complex.exp (atAngle z t)*(R:ℂ)) → g 1=f j ⟨z,hz⟩:=by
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

end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_fixed_sufficiently_shallow_nonflat_primary_seed_carries_an_infinite_chain_of_genuine_same_leaf_logarithmic_patches_with_exact_radial_centers_and_square_root_height_growth
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_true_square_root_height_radial_family_on_one_nonflat_primary_leaf_has_joint_lifts_over_quadratic_angular_windows_with_five_eighths_height_growth
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.at_all_exterior_radii_the_logarithmic_patches_of_one_fixed_sufficiently_shallow_primary_seed_match_on_their_whole_shared_angular_edges
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_genuine_square_root_shallow_radial_ray_on_a_nonflat_primary_leaf_extends_on_one_whole_open_two_sided_quadratic_angular_horn_with_unique_physical_vertical_continuations
