import TwoAxisHelicoid.PaperRecenteredPhysicalLogarithmicPathLifts
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit

section
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_compact_logarithmic_window_with_bounded_inward_travel_has_a_joint_actual_primary_leaf_section_with_uniform_relative_height_through_each_shallow_nonflat_seed
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|)
    (K:Set ℂ)(compact:IsCompact K){M:ℝ}(mp:0≤M)(right:∀z∈K,-M≤z.re):
    ∃B>0,∃A≥(1:ℝ),∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬D.flatPlane n (inner ℝ y n) → inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
    ∃F:C(K,E3),(∀z:K,z.val=0 → F z=y) ∧
      ∀z:K,F z∈D.leaf y ∧ P (F z)=Complex.exp z.val*P y ∧ inner ℝ (F z) n≤A*inner ℝ y n := by
  let _ :CompactSpace K:=isCompact_iff_compactSpace.mp compact
  let β:C(unitInterval×K,ℂ):=⟨fun u=>Complex.exp ((u.1.val:ℂ)*u.2.val),Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd))⟩
  have base(z:K):β (0,z)=1:=by simp [β]
  have ext(t:unitInterval)(z:K):Real.exp (-M)≤‖β (t,z)‖:=by
    change Real.exp (-M)≤‖Complex.exp _‖
    rw [Complex.norm_exp,Real.exp_le_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left (right _ z.property) t.property.1,mul_le_mul_of_nonneg_right t.property.2 mp]
  obtain ⟨B,bp,ρ,rp,all⟩:=every_equicontinuous_family_of_primary_paths_above_a_fixed_normalized_inner_radius_lifts_jointly_from_a_scale_invariant_cone (T:=K) D flat normal P pn split (Real.exp_pos (-M))
  obtain ⟨τ,τp,uniform⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous β.continuous) ρ rp
  obtain ⟨A,a1,d,dp,lift⟩:=all τ τp
  refine ⟨B,bp,A,a1,d,dp,?_⟩
  intro y yr far nf low
  obtain ⟨G,_,still,along⟩:=lift β base ext (fun z t u near=>uniform (by simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0≤dist t u)] using near : dist (t,z) (u,z)<τ)) y yr far nf low
  let F:C(K,E3):=⟨fun z=>G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨F,fun z hz=>still z (fun t=>by simp [β,hz]) 1,?_⟩
  intro z
  obtain ⟨leaf,proj,upper⟩:=along 1 z
  exact ⟨leaf,by simpa [β,F] using proj,upper⟩
end

section
set_option maxHeartbeats 950000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem each_uniform_logarithmic_unit_step_through_moving_shallow_marks_on_one_nonflat_primary_leaf_has_a_joint_continuous_endpoint_with_one_relative_height_bound
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
      ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀v:C(T,ℂ),(∀t,‖v t‖≤1) →
      (∀t,p t∈D.leaf x ∧ B<‖P (p t)‖ ∧ h (p t)∈Ioo (0:ℝ) (d*‖P (p t)‖)) →
      ∃q:C(T,E3),(∀t,v t=0 → q t=p t) ∧ ∀t,q t∈D.leaf x ∧ P (q t)=Complex.exp (v t)*P (p t) ∧
        h (q t)∈Ioc (0:ℝ) (A*h (p t)):=by
  intro P h
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  let K:=closedBall (0:ℂ) 1
  have left(z:ℂ)(hz:z∈K): -(1:ℝ)≤z.re:=by
    have norm:‖z‖≤1:=by simpa only [K,mem_closedBall,dist_zero_right] using hz
    linarith only [abs_le.mp ((Complex.abs_re_le_norm z).trans norm)]
  obtain ⟨R,_,A,a1,δ,δp,disk⟩:=every_compact_logarithmic_window_with_bounded_inward_travel_has_a_joint_actual_primary_leaf_section_with_uniform_relative_height_through_each_shallow_nonflat_seed D flat normal P pn split K (isCompact_closedBall _ _) (show (0:ℝ)≤1 by norm_num) left
  obtain ⟨S,sp,κ,κp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  let b:=Real.exp (-1)
  have bp:0<b:=Real.exp_pos _
  have ap:0<A:=zero_lt_one.trans_le a1
  refine ⟨A,a1,max R (S/b),(div_pos sp bp).trans_le (le_max_right _ _),min δ (κ*b/A),lt_min δp (div_pos (mul_pos κp bp) ap),?_⟩
  intro x xr nf T _ p v size marks
  let M:=D.leaf x
  let X:M→E3:=Subtype.val
  have emb:Topology.IsEmbedding X:=IsEmbedding.subtypeVal
  let V:Set M:={q | S<‖X q‖ ∧ |h (X q)|<κ*‖X q‖}
  have op:IsOpen V:=(isOpen_lt continuous_const emb.continuous.norm).inter (isOpen_lt (emb.continuous.inner continuous_const).abs (continuous_const.mul emb.continuous.norm))
  have loc:IsLocalHomeomorphOn (fun q:M=>P (X q)) V:=by
    apply D.transverse_projection_is_local_homeomorph_on_spatial_leaf flat xr nf P V
    intro q qv v vt kill
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|inner ℝ u n|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have hi:=quarter (X q) (D.leaf_subset_regular xr q.property) qv.1 qv.2 v vt
    have uz:‖u‖=0:=by linarith only [lo,show |inner ℝ u n|≤‖u‖/4 from hi,norm_nonneg u]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp uz)
  let β:C(unitInterval×T,ℂ):=⟨fun u=>Complex.exp ((u.1.val:ℂ)*v u.2)*P (p u.2),by fun_prop⟩
  let base:T→M:=fun q=>⟨p q,(marks q).1⟩
  have cb:Continuous base:=emb.continuous_iff.mpr p.continuous
  let good:=fun (q:T)(_t:unitInterval)(z:M)=>h (X z)∈Ioc (0:ℝ) (A*h (p q))
  obtain ⟨G,start,info⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family _ op loc β base cb good (by
    intro q
    obtain ⟨leaf,large,pos,low⟩:=marks q
    have nf':¬D.flatPlane n (h (p q)):=by
      intro fq
      by_cases e:h x=h (p q)
      · exact nf (by rwa [e])
      · rcases D.height_order fq xr e with up|dn
        · exact (lt_irrefl _) (up _ leaf)
        · exact (lt_irrefl _) (dn _ leaf)
    obtain ⟨F,center,all⟩:=disk (p q) (D.leaf_subset_regular xr leaf) ((le_max_left _ _).trans_lt large) nf' ⟨pos,low.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩
    have eq:D.leaf (p q)=D.leaf x:=(D.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.mem_leaf_self _) leaf
    let r:unitInterval→K:=fun t=>⟨((t.val:ℂ)*v q),by
      rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg t.property.1]
      exact (mul_le_mul t.property.2 (size q) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
    have cr:Continuous r:=Continuous.subtype_mk (by fun_prop) _
    let f:unitInterval→M:=fun t=>⟨F (r t),show F (r t)∈D.leaf x from eq ▸ (all _).1⟩
    have cf:Continuous f:=emb.continuous_iff.mpr (F.continuous.comp cr)
    have positive:∀z∈D.leaf (p q),0<h z:=(D.height_order flat (D.leaf_subset_regular xr leaf) pos.ne').resolve_right (fun bad=>pos.asymm (bad _ (D.mem_leaf_self _)))
    refine ⟨⟨f,cf⟩,Subtype.ext (center _ (by simp [r])),?_⟩
    intro t
    obtain ⟨fl,pr,ub⟩:=all (r t)
    have hp:=positive _ fl
    have wide:b*‖P (p q)‖≤‖X (f t)‖:=by
      apply le_trans _ (pn _)
      change b*‖P (p q)‖≤‖P (F (r t))‖
      rw [pr,norm_mul,Complex.norm_exp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (left _ (r t).property)) (norm_nonneg _)
    have hi:A*h (p q)<κ*(b*‖P (p q)‖):=by
      have m:=low.trans_le (mul_le_mul_of_nonneg_right (min_le_right δ (κ*b/A)) (norm_nonneg (P (p q))))
      rw [show κ*b/A*‖P (p q)‖=κ*(b*‖P (p q)‖)/A by ring] at m
      simpa only [mul_comm A] using (lt_div_iff₀ ap).mp m
    exact ⟨⟨(by simpa only [mul_comm b] using (div_lt_iff₀ bp).mp ((le_max_right _ _).trans_lt large) : S<b*‖P (p q)‖).trans_le wide,(by change |h (X (f t))|<κ*‖X (f t)‖;rw [abs_of_pos (show 0<h (X (f t)) from hp)];exact (ub.trans_lt hi).trans_le (mul_le_mul_of_nonneg_left wide κp.le))⟩,pr,⟨hp,ub⟩⟩)
  let Q:C(T,E3):=⟨fun t=>X (G (1,t)),emb.continuous.comp (G.continuous.comp (continuous_const.prodMk continuous_id))⟩
  refine ⟨Q,?_,?_⟩
  · intro t zero
    let f:C(unitInterval,M):=⟨fun i=>G (i,t),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    exact congrArg X (one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space _ loc f (ContinuousMap.const _ (base t)) (fun i=>(info i t).1) (fun i=>by change P (X (G (i,t)))=P (p t);rw [(info i t).2.1];simp [β,zero]) 0 (start t) 1)
  · intro t
    exact ⟨(G (1,t)).property,by simpa [β,Q] using (info 1 t).2.1,(info 1 t).2.2⟩
end

section
set_option maxHeartbeats 950000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem every_finite_logarithmic_window_about_a_shallow_nonflat_exterior_seed_carries_its_same_physical_leaf_height_as_a_genuine_ordered_minimal_graph_on_the_whole_interior
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {K:Set ℂ}(compact:IsCompact K)(zero:(0:ℂ)∈K){M:ℝ}(mp:0≤M)(lower:∀z∈K,-M≤z.re):
    let P:=concentrationPlaneProjection flat.1
    ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬D.flatPlane n (inner ℝ y n) →
    inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
    let b:=Complex.log (P y)
    ∃Y:ℂ→E3,Y b=y ∧ ContinuousOn Y ((fun z=>z-b) ⁻¹' K) ∧
      (∀z:ℂ,z-b∈K → Y z∈D.leaf y ∧ P (Y z)=Complex.exp z ∧ 0< inner ℝ (Y z) n) ∧
      CMLogSeparationPair (fun _=>0) (fun z=>inner ℝ (Y z) n) ((fun z=>z-b) ⁻¹' interior K) := by
  classical
  intro P
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨R,rp,A,a1,d,dp,draw⟩:=every_compact_logarithmic_window_with_bounded_inward_travel_has_a_joint_actual_primary_leaf_section_with_uniform_relative_height_through_each_shallow_nonflat_seed D flat normal P pn split K compact mp lower
  obtain ⟨S,_,κ,κp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  let σ:=Real.exp (-M)
  have sp:0<σ:=Real.exp_pos _
  have ap:=zero_lt_one.trans_le a1
  refine ⟨max R (S/σ),rp.trans_le (le_max_left _ _),min d ((κ*σ)/A),lt_min dp (div_pos (mul_pos κp sp) ap),?_⟩
  intro y yr far nf hy b
  have large:R<‖P y‖:=(le_max_left _ _).trans_lt far
  have yp:0<‖P y‖:=rp.trans large
  have eb:Complex.exp b=P y:=Complex.exp_log (norm_pos_iff.mp yp)
  have low:=hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg (P y)))
  obtain ⟨F,center,all⟩:=draw y yr large nf ⟨hy.1,low⟩
  have positive:∀q∈D.leaf y,0< inner ℝ q n:=(D.height_order flat yr hy.1.ne').resolve_right (fun bad=>hy.1.asymm (bad y (D.mem_leaf_self _)))
  let Y:ℂ→E3:=fun z=>if h:z-b∈K then F ⟨z-b,h⟩ else y
  have yk{z:ℂ}(hz:z-b∈K):Y z=F ⟨z-b,hz⟩:=dite_eq_left hz
  have inleaf(z:ℂ):Y z∈D.leaf y:=by
    by_cases hz:z-b∈K
    · rw [yk hz];exact (all _).1
    · rw [show Y z=y from dite_eq_right hz];exact D.mem_leaf_self _
  have cy:ContinuousOn Y ((fun z=>z-b) ⁻¹' K):=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (F.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) (fun z=>z.property))).congr (fun z=>(yk z.property).symm)
  have py{z:ℂ}(hz:z-b∈K):P (Y z)=Complex.exp z:=by
    rw [yk hz,(all _).2.1]
    change Complex.exp (z-b)*P y=Complex.exp z
    rw [←eb,←Complex.exp_add,sub_add_cancel]
  refine ⟨Y,?_,cy,fun z hz=>⟨inleaf z,py hz,positive _ (inleaf _)⟩,?_⟩
  · have bz:b-b∈K:=sub_self b ▸ zero
    exact (yk bz).trans (center _ (sub_self b))
  let U: Set ℂ:=(fun z=>z-b) ⁻¹' interior K
  have op:IsOpen U:=isOpen_interior.preimage (continuous_id.sub continuous_const)
  have inc:U⊆(fun z=>z-b) ⁻¹' K:=preimage_mono interior_subset
  have hi:A*inner ℝ y n<κ*(σ*‖P y‖):=by
    have q:=hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) yp.le)
    rw [show ((κ*σ)/A)*‖P y‖=κ*(σ*‖P y‖)/A by ring] at q
    simpa only [mul_comm A] using (lt_div_iff₀ ap).mp q
  have tilt(z:ℂ)(zu:z∈U):∀v∈D.tangentPlane (Y z),|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4:=by
    have zk:z-b∈K:=inc zu
    have scale:σ*‖P y‖≤‖Y z‖:=calc
      _ ≤ ‖Complex.exp (z-b)‖*‖P y‖:=mul_le_mul_of_nonneg_right (by rw [Complex.norm_exp];exact Real.exp_le_exp.mpr (lower _ zk)) yp.le
      _ = ‖P (Y z)‖:=by rw [yk zk,(all _).2.1,norm_mul]
      _ ≤ _ :=pn _
    have sz:S<σ*‖P y‖:=by simpa only [mul_comm σ] using (div_lt_iff₀ sp).mp ((le_max_right _ _).trans_lt far)
    apply quarter _ (D.leaf_subset_regular yr (inleaf _)) (sz.trans_le scale)
    rw [abs_of_pos (positive _ (inleaf z))]
    have floor:=((all (⟨z-b,zk⟩:K)).2.2.trans_lt hi).trans_le (mul_le_mul_of_nonneg_left scale κp.le)
    rw [yk zk] at *
    exact floor
  exact D.log_pair_with_zero flat yr nf op Y inleaf (cy.mono inc) (fun z hz=>py (inc hz)) (fun z _=>positive _ (inleaf z)) tilt
end

section
set_option maxHeartbeats 950000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem moving_marks_on_one_actual_nonflat_primary_leaf_admit_joint_logarithmic_steps_of_integer_radius_with_explicit_inner_radius_and_heights
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
      ∀N:ℕ,0<N → ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀u:C(T,ℂ),(∀t,‖u t‖≤N) →
      (∀t,p t∈D.leaf x ∧ B<Real.exp (-(N:ℝ))*‖P (p t)‖ ∧ 0<h (p t) ∧ A^N*h (p t)<d*(Real.exp (-(N:ℝ))*‖P (p t)‖)) →
      ∃F:C(T,E3),(∀t,u t=0 → F t=p t) ∧ ∀t,F t∈D.leaf x ∧ P (F t)=Complex.exp (u t)*P (p t) ∧ h (F t)∈Ioc (0:ℝ) (A^N*h (p t)):=by
  intro P h
  obtain ⟨A,a1,B,bp,d,dp,step⟩:=each_uniform_logarithmic_unit_step_through_moving_shallow_marks_on_one_nonflat_primary_leaf_has_a_joint_continuous_endpoint_with_one_relative_height_bound D flat normal
  refine ⟨A,a1,B,bp,d,dp,?_⟩
  intro x xr nf N np T _ p u sizeU marks
  have nr:0<(N:ℝ):=by exact_mod_cast np
  have nz:(N:ℂ)≠0:=by exact_mod_cast np.ne'
  let v:C(T,ℂ):=⟨fun z=>u z/(N:ℂ),u.continuous.div_const _⟩
  have size(z:T):‖v z‖≤1:=by
    change ‖u z/(N:ℂ)‖≤1
    rw [norm_div,Complex.norm_natCast,div_le_one nr]
    exact sizeU z
  have build(i:ℕ)(ile:i≤N):∃f:C(T,E3),(∀t,u t=0 → f t=p t) ∧ ∀t,f t∈D.leaf x ∧
      P (f t)=Complex.exp ((i:ℂ)*v t)*P (p t) ∧ h (f t)∈Ioc (0:ℝ) (A^i*h (p t)):=by
    induction i with
    | zero =>
      refine ⟨p,fun _ _=>rfl,fun t=>⟨(marks t).1,?_,(marks t).2.2.1,?_⟩⟩ <;> simp
    | succ j ih =>
      have jle:=Nat.le_trans (Nat.le_succ j) ile
      obtain ⟨f,start,all⟩:=ih jle
      have base(t:T):Real.exp (-(N:ℝ))*‖P (p t)‖≤‖P (f t)‖:=by
        rw [(all t).2.1,norm_mul,Complex.norm_exp]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        have re:= (abs_le.mp ((Complex.abs_re_le_norm (v t)).trans (size t))).1
        have jj:(j:ℝ)≤N:=by exact_mod_cast jle
        simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
        nlinarith only [jj,mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr re)]
      obtain ⟨q,cent,next⟩:=step x xr nf f v size (by
        intro t
        obtain ⟨mem,_,hp,up⟩:=all t
        exact ⟨mem,(marks t).2.1.trans_le (base t),hp,(up.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a1 jle) (marks t).2.2.1.le)).trans_lt ((marks t).2.2.2.trans_le (mul_le_mul_of_nonneg_left (base t) dp.le))⟩)
      refine ⟨q,fun t tz=>(cent t (by simp [v,tz])).trans (start t tz),?_⟩
      intro t
      obtain ⟨mem,pr,hp,up⟩:=next t
      refine ⟨mem,?_,hp,up.trans ((mul_le_mul_of_nonneg_left (all t).2.2.2 (zero_le_one.trans a1)).trans_eq ?_)⟩
      · rw [pr,(all t).2.1,←mul_assoc,←Complex.exp_add]
        congr 2
        push_cast
        ring
      · rw [pow_succ];ring
  obtain ⟨F,center,all⟩:=build N le_rfl
  refine ⟨F,center,fun z=>⟨(all z).1,?_,(all z).2.2⟩⟩
  rw [(all z).2.1,show (N:ℂ)*v z=u z by change (N:ℂ)*(u z/N)=_;field_simp]
end

end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_compact_logarithmic_window_with_bounded_inward_travel_has_a_joint_actual_primary_leaf_section_with_uniform_relative_height_through_each_shallow_nonflat_seed
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.each_uniform_logarithmic_unit_step_through_moving_shallow_marks_on_one_nonflat_primary_leaf_has_a_joint_continuous_endpoint_with_one_relative_height_bound
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_finite_logarithmic_window_about_a_shallow_nonflat_exterior_seed_carries_its_same_physical_leaf_height_as_a_genuine_ordered_minimal_graph_on_the_whole_interior
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.moving_marks_on_one_actual_nonflat_primary_leaf_admit_joint_logarithmic_steps_of_integer_radius_with_explicit_inner_radius_and_heights
