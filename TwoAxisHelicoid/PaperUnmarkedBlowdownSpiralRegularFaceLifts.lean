import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralHarmonicCharts
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0):
    ∃R>0,∃δ>0,∀x∈D.L\D.P,R<‖x‖ → |inner ℝ x n|<δ*‖x‖ →
      ∀v∈D.atlas.tangentPlane x,|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4 := by
  obtain ⟨m,B,η,K,fm,bp,ep,kp,tilt⟩:=the_tangent_tilt_of_every_far_equatorial_leaf_of_an_arbitrary_original_blowdown_is_controlled_by_its_relative_distance_from_every_parallel_flat_level
    s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside fm flat
  have equiv(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by
    rcases parallel with rfl|neg
    · rfl
    · rw [neg,inner_neg_right,abs_neg]
  refine ⟨B,bp,min η ((1/4)/K),lt_min ep (div_pos (by norm_num) kp),?_⟩
  intro x reg far height v vt
  rw [←equiv] at height ⊢
  have xp:=bp.trans far
  have small:=height.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) xp.le)
  have scaled:=height.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) xp.le)
  have eq:=tilt x reg far small 0 fm v vt
  rw [sub_zero] at eq
  have hK:K*|inner ℝ x m|≤(1/4)*‖x‖:=calc
    _ ≤ K*(((1/4)/K)*‖x‖) := mul_le_mul_of_nonneg_left scaled kp.le
    _ = _ := by field_simp
  apply le_of_mul_le_mul_left (a:=‖x‖) _ xp
  exact eq.trans ((mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans_eq (by ring))
end

section
set_option maxHeartbeats 1200000
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_equicontinuous_family_of_primary_paths_above_a_fixed_normalized_inner_radius_lifts_jointly_from_a_scale_invariant_cone
    {T:Type*}[TopologicalSpace T]{s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){σ:ℝ}(sp:0<σ):
    ∃B>0,∃ρ>0,∀τ>0,∃A≥(1:ℝ),∃d>0,∀β:C(unitInterval×T,ℂ),
    (∀z,β (0,z)=1) → (∀t z,σ≤‖β (t,z)‖) →
    (∀z,∀t u:unitInterval,dist t u<τ → dist (β (t,z)) (β (u,z))<ρ) →
    ∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) → inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
    ∃G:C(unitInterval×T,E3),(∀z,G (0,z)=y) ∧ (∀z,(∀t,β (t,z)=1) → ∀t,G (t,z)=y) ∧ ∀t z,G (t,z)∈D.atlas.leaf y ∧
      P (G (t,z))=β (t,z)*P y ∧ inner ℝ (G (t,z)) n≤A*inner ℝ y n := by
  classical
  obtain ⟨R,rp,ρ,ρp,lifts⟩:=one_time_modulus_controls_the_multiplicative_height_of_normalized_primary_path_lifts_above_any_fixed_positive_inner_radius D flat P pn split sp
  obtain ⟨S,_,κ,κp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  let B:=max R (S/σ)
  refine ⟨B,rp.trans_le (le_max_left _ _),ρ,ρp,?_⟩
  intro τ τp
  obtain ⟨A,a1,δ,dp,lift⟩:=lifts τ τp
  have ap:0<A:=zero_lt_one.trans_le a1
  let d:=min δ ((κ*σ)/A)
  refine ⟨A,a1,d,lt_min dp (div_pos (mul_pos κp sp) ap),?_⟩
  intro β base exterior modulus y yr far nonflat yh
  let h:=fun v:E3=>inner ℝ v n
  have small:A*h y<κ*(σ*‖P y‖):=by
    have low:=yh.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right δ ((κ*σ)/A)) (norm_nonneg (P y)))
    have swap:((κ*σ)/A)*‖P y‖=κ*(σ*‖P y‖)/A:=by ring
    rw [swap] at low
    simpa only [mul_comm A] using (lt_div_iff₀ ap).mp low
  have positive:∀v∈D.atlas.leaf y,0<h v:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr yh.1.ne').resolve_right (fun bad=>yh.1.asymm (bad y (D.atlas.mem_leaf_self _)))
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr nonflat
  let L:=IntrinsicBlowdownLeaf D.atlas y
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer yr (fun v hv=>D.regular v hv.2) D.hits N nc nu no single
  have projC:Continuous (fun q:L=>P (X q)):=P.continuous.comp emb.continuous
  have hC:Continuous (fun q:L=>h (X q)):=emb.continuous.inner continuous_const
  let V:Set L:={q | S<‖P (X q)‖ ∧ 0<h (X q) ∧ h (X q)<κ*‖P (X q)‖}
  have op:IsOpen V:=(isOpen_lt continuous_const projC.norm).inter ((isOpen_lt continuous_const hC).inter (isOpen_lt hC (continuous_const.mul projC.norm)))
  have loc:IsLocalHomeomorphOn (fun q:L=>P (X q)) V:=by
    apply D.atlas.intrinsic_transverse_projection_locally_homeomorphic yr
    intro q qv v vt kill
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|inner ℝ u n|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have hi:=quarter (X q) (D.atlas.leaf_subset_regular yr q.mem_leaf) (qv.1.trans_le (pn _)) (by
      change |h (X q)|<_
      rw [abs_of_pos qv.2.1]
      exact qv.2.2.trans_le (mul_le_mul_of_nonneg_left (pn _) κp.le)) v vt
    have uz:‖u‖=0:=by linarith only [lo,show |inner ℝ u n|≤‖u‖/4 from hi,norm_nonneg u]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp uz)
  let b:C(unitInterval×T,ℂ):=⟨fun u=>β u*P y,β.continuous.mul continuous_const⟩
  let p:L:=⟨y,D.atlas.mem_leaf_self y⟩
  obtain ⟨G,start,all⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family (fun q:L=>P (X q)) op loc b (fun _=>p) continuous_const (fun _ _ q=>h (X q)≤A*h y) (by
    intro z
    let f:C(unitInterval,ℂ):=⟨fun t=>β (t,z),β.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have large:R<‖P y‖:=(le_max_left _ _).trans_lt far
    have low:h y<δ*‖P y‖:=yh.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    obtain ⟨g,g0,along⟩:=lift f (base z) (fun t=>exterior t z) (modulus z) y yr large ⟨yh.1,low⟩
    let g'(t:unitInterval):L:=⟨g t,(along t).1⟩
    have cg:Continuous g':=emb.continuous_iff.mpr g.continuous
    refine ⟨⟨g',cg⟩,IntrinsicBlowdownLeaf.ext g0,?_⟩
    intro t
    have wide:σ*‖P y‖≤‖P (g t)‖:=by rw [(along t).2.1,norm_mul];exact mul_le_mul_of_nonneg_right (show σ≤‖f t‖ from exterior t z) (norm_nonneg _)
    have far':S<σ*‖P y‖:=by simpa only [mul_comm σ] using (div_lt_iff₀ sp).mp ((le_max_right _ _).trans_lt far)
    exact ⟨⟨far'.trans_le wide,positive _ (along t).1,((along t).2.2.trans_lt small).trans_le (mul_le_mul_of_nonneg_left wide κp.le)⟩,(along t).2.1,(along t).2.2⟩)
  refine ⟨⟨fun u=>X (G u),emb.continuous.comp G.continuous⟩,fun z=>congrArg X (start z),?_,fun t z=>⟨(G (t,z)).mem_leaf,(all t z).2.1,(all t z).2.2⟩⟩
  intro z still t
  let curve:C(unitInterval,L):=⟨fun i=>G (i,z),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have eq:=one_regular_lift_determines_every_other_lift_on_a_connected_parameter_space (fun q:L=>P (X q)) loc curve (ContinuousMap.const _ p) (fun i=>(all i z).1) (fun i=>by change P (X (G (i,z)))=P y;rw [(all i z).2.1];change β (i,z)*P y=P y;rw [still,one_mul]) 0 (start z)
  exact congrArg X (eq t)
end

section
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_compact_logarithmic_window_with_bounded_inward_travel_has_a_joint_actual_primary_leaf_section_with_uniform_relative_height_through_each_shallow_nonflat_seed
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|)
    (K:Set ℂ)(compact:IsCompact K){M:ℝ}(mp:0≤M)(right:∀z∈K,-M≤z.re):
    ∃B>0,∃A≥(1:ℝ),∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) → inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
    ∃F:C(K,E3),(∀z:K,z.val=0 → F z=y) ∧
      ∀z:K,F z∈D.atlas.leaf y ∧ P (F z)=Complex.exp z.val*P y ∧ inner ℝ (F z) n≤A*inner ℝ y n := by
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
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀v:C(T,ℂ),(∀t,‖v t‖≤1) →
      (∀t,p t∈D.atlas.leaf x ∧ B<‖P (p t)‖ ∧ h (p t)∈Ioo (0:ℝ) (d*‖P (p t)‖)) →
      ∃q:C(T,E3),(∀t,v t=0 → q t=p t) ∧ ∀t,q t∈D.atlas.leaf x ∧ P (q t)=Complex.exp (v t)*P (p t) ∧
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
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun q:s.carrier=>ν (coordinateToEuclidean (s.position q))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat xr nf
  let M:=IntrinsicBlowdownLeaf D.atlas x
  let _:=D.atlas.intrinsicLeafTopology xr
  let _:=D.atlas.intrinsicLeaf_hausdorff xr
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=x)
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer xr (fun q hq=>D.regular q hq.2) D.hits N nc nu no single
  let V:Set M:={q | S<‖X q‖ ∧ |h (X q)|<κ*‖X q‖}
  have op:IsOpen V:=(isOpen_lt continuous_const emb.continuous.norm).inter (isOpen_lt (emb.continuous.inner continuous_const).abs (continuous_const.mul emb.continuous.norm))
  have loc:IsLocalHomeomorphOn (fun q:M=>P (X q)) V:=by
    apply D.atlas.intrinsic_transverse_projection_locally_homeomorphic xr
    intro q qv v vt kill
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|inner ℝ u n|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have hi:=quarter (X q) (D.atlas.leaf_subset_regular xr q.mem_leaf) qv.1 qv.2 v vt
    have uz:‖u‖=0:=by linarith only [lo,show |inner ℝ u n|≤‖u‖/4 from hi,norm_nonneg u]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp uz)
  let β:C(unitInterval×T,ℂ):=⟨fun u=>Complex.exp ((u.1.val:ℂ)*v u.2)*P (p u.2),by fun_prop⟩
  let base:T→M:=fun q=>⟨p q,(marks q).1⟩
  have cb:Continuous base:=emb.continuous_iff.mpr p.continuous
  let good:=fun (q:T)(_t:unitInterval)(z:M)=>h (X z)∈Ioc (0:ℝ) (A*h (p q))
  obtain ⟨G,start,info⟩:=independently_chosen_controlled_physical_lifts_give_a_continuous_family _ op loc β base cb good (by
    intro q
    obtain ⟨leaf,large,pos,low⟩:=marks q
    have nf':¬IsFlatBlowdownPlane D.atlas n (h (p q)):=by
      intro fq
      by_cases e:h x=h (p q)
      · exact nf (by rwa [e])
      · rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside fq xr e with up|dn
        · exact (lt_irrefl _) (up _ leaf)
        · exact (lt_irrefl _) (dn _ leaf)
    obtain ⟨F,center,all⟩:=disk (p q) (D.atlas.leaf_subset_regular xr leaf) ((le_max_left _ _).trans_lt large) nf' ⟨pos,low.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩
    have eq:D.atlas.leaf (p q)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) leaf
    let r:unitInterval→K:=fun t=>⟨((t.val:ℂ)*v q),by
      rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg t.property.1]
      exact (mul_le_mul t.property.2 (size q) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
    have cr:Continuous r:=Continuous.subtype_mk (by fun_prop) _
    let f:unitInterval→M:=fun t=>⟨F (r t),eq ▸ (all _).1⟩
    have cf:Continuous f:=emb.continuous_iff.mpr (F.continuous.comp cr)
    have positive:∀z∈D.atlas.leaf (p q),0<h z:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat (D.atlas.leaf_subset_regular xr leaf) pos.ne').resolve_right (fun bad=>pos.asymm (bad _ (D.atlas.mem_leaf_self _)))
    refine ⟨⟨f,cf⟩,IntrinsicBlowdownLeaf.ext (center _ (by simp [r])),?_⟩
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
    exact ⟨(G (1,t)).mem_leaf,by simpa [β,Q] using (info 1 t).2.1,(info 1 t).2.2⟩
end

section
set_option maxHeartbeats 950000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem moving_marks_on_one_actual_nonflat_primary_leaf_admit_joint_logarithmic_steps_of_integer_radius_with_explicit_inner_radius_and_heights
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃A≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀N:ℕ,0<N → ∀{T:Type*}[TopologicalSpace T],∀p:C(T,E3),∀u:C(T,ℂ),(∀t,‖u t‖≤N) →
      (∀t,p t∈D.atlas.leaf x ∧ B<Real.exp (-(N:ℝ))*‖P (p t)‖ ∧ 0<h (p t) ∧ A^N*h (p t)<d*(Real.exp (-(N:ℝ))*‖P (p t)‖)) →
      ∃F:C(T,E3),(∀t,u t=0 → F t=p t) ∧ ∀t,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp (u t)*P (p t) ∧ h (F t)∈Ioc (0:ℝ) (A^N*h (p t)):=by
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
  have build(i:ℕ)(ile:i≤N):∃f:C(T,E3),(∀t,u t=0 → f t=p t) ∧ ∀t,f t∈D.atlas.leaf x ∧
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

section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem near_each_regular_central_face_point_every_sufficiently_low_positive_primary_leaf_seed_extends_to_a_uniform_horizontal_graph_with_two_sided_multiplicative_height_control
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){w:E3}(regular:w∉D.P):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∃η ρ δ:ℝ,0<η ∧ 0<ρ ∧ 0<δ ∧ ∀y∈D.L\D.P,dist y w<η→0<H y→H y<δ→
      ∃G:C(ball (P y) ρ,E3),(∀z,P y=z.val→G z=y) ∧
        ∀z,G z∈D.atlas.leaf y ∧ P (G z)=z.val ∧ H y/2≤H (G z) ∧ H (G z)≤2*H y:=by
  intro P H
  obtain ⟨η,R,m,B,ep,rp,rsmall,mp,_,charts⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks D.finer D.atlas regular (D.regular w regular) D.hits D.outside
  let ρ:=m*(R/256)/2
  let δ:=m*R/128
  have posρ:0<ρ:=by dsimp [ρ];positivity
  have posδ:0<δ:=by dsimp [δ];positivity
  refine ⟨η,ρ,δ,ep,posρ,posδ,?_⟩
  intro y yr near hp low
  obtain ⟨Q,_,leaf,chords,_⟩:=charts y yr.1 near
  let X:=fun u:ℂ=>coordinateToEuclidean (Q.position u)
  have x0:X 0=y:=Q.center
  have positive:∀v∈D.atlas.leaf y,0<H v:=by
    have yp:0 < inner ℝ y n:=(real_inner_comm n y) ▸ hp
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr yp.ne').resolve_right (fun bad=>yp.asymm (bad y (D.atlas.mem_leaf_self _)))
    intro v hv
    change 0 < inner ℝ n v
    rw [real_inner_comm]
    exact all _ hv
  have dom:closedBall (0:ℂ) R⊆ball 0 (1/4096):=closedBall_subset_ball rsmall
  have ct:ContinuousOn X (closedBall 0 R):=(coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn).mono dom
  have harmonic:HarmonicOnNhd (fun u=>H (X u)) (ball 0 R):=fun z hz=>(Q.harmonic z (dom (ball_subset_closedBall hz))).comp_CLM ((innerSL ℝ n).comp coordinateToEuclidean)
  have small:64*H (X 0)/R≤ m/2:=by
    rw [x0]
    apply (div_le_iff₀ rp).mpr
    change H y< m*R/128 at low
    linarith only [low]
  obtain ⟨T,t0,properties⟩:=a_uniformly_chord_bounded_minimal_disk_admits_a_horizontal_inverse_section_through_its_low_positive_center_with_height_comparable_to_that_center X flat.1 rp mp ct (fun u hu v hv=>(chords u hu v hv).1) harmonic (fun u hu=>positive _ (leaf u (ball_subset_closedBall hu))) small
  let V:=ball (P y) ρ
  let k(z:V):ball (P (X 0)) ρ:=⟨z.val,by rw [x0];exact z.property⟩
  have kc:Continuous k:=Continuous.subtype_mk continuous_subtype_val _
  have sub:closedBall (0:ℂ) (R/256)⊆closedBall 0 R:=closedBall_subset_closedBall (by linarith)
  let G:C(V,E3):=⟨fun z=>X (T (k z)),ct.comp_continuous (T.continuous.comp kc) (fun z=>sub (properties (k z)).1)⟩
  refine ⟨G,?_,?_⟩
  · intro z eq
    have ke:k z=⟨P (X 0),mem_ball_self posρ⟩:=Subtype.ext (eq.symm.trans (congrArg P x0.symm))
    change X (T (k z))=y
    rw [ke,t0,x0]
  · intro z
    obtain ⟨inDisk,inj,lo,hi⟩:=properties (k z)
    exact ⟨leaf _ (sub inDisk),inj,(congrArg (fun v=>H v/2) x0.symm).le.trans lo,hi.trans_eq (congrArg (fun v=>2*H v) x0)⟩
end

section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem a_compact_regular_face_window_has_one_common_radius_for_all_sufficiently_low_exact_positive_leaf_graphs_with_uniform_two_sided_height_control
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){K:Set E3}(compact:IsCompact K)(regular:∀w∈K,w∉D.P):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∃r>0,∀w∈K,∀y∈D.L\D.P,dist y w<r→0<H y→H y<r→
      ∃G:C(ball (P y) r,E3),(∀z,P y=z.val→G z=y) ∧
        ∀z,G z∈D.atlas.leaf y ∧ P (G z)=z.val ∧ H y/2≤H (G z) ∧ H (G z)≤2*H y:=by
  classical
  intro P H
  by_cases non:K.Nonempty
  · choose η ρ δ ep rp dp localGraph using fun w:K=>D.near_each_regular_central_face_point_every_sufficiently_low_positive_primary_leaf_seed_extends_to_a_uniform_horizontal_graph_with_two_sided_multiplicative_height_control flat (regular w w.property)
    let U(w:K):=ball w.val (η w/2)
    obtain ⟨F,cover⟩:=compact.elim_finite_subcover U (fun _=>isOpen_ball) (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (ep _))⟩)
    obtain ⟨w,hw⟩:=non
    obtain ⟨v,vF,_⟩:=mem_iUnion₂.mp (cover hw)
    have fne:F.Nonempty:=⟨v,vF⟩
    let amount(z:K):=min (η z/2) (min (ρ z) (δ z))
    let r:=F.inf' fne amount
    have good:0<r:=(Finset.lt_inf'_iff fne).mpr (fun z _=>lt_min (half_pos (ep _)) (lt_min (rp _) (dp _)))
    refine ⟨r,good,?_⟩
    intro x xK y yr near pos low
    obtain ⟨z,zF,xnear⟩:=mem_iUnion₂.mp (cover xK)
    have small:r≤amount z:=Finset.inf'_le _ zF
    have sr:r≤η z/2:=small.trans (min_le_left _ _)
    have sρ:r≤ρ z:=small.trans ((min_le_right _ _).trans (min_le_left _ _))
    have sδ:r≤δ z:=small.trans ((min_le_right _ _).trans (min_le_right _ _))
    have actual:dist y z.val<η z:=by
      change dist x z.val<η z/2 at xnear
      linarith only [dist_triangle y x z.val,near,sr,xnear]
    obtain ⟨G,center,law⟩:=localGraph z y yr actual pos (low.trans_le sδ)
    let k(t:ball (P y) r):ball (P y) (ρ z):=⟨t.val,ball_subset_ball sρ t.property⟩
    refine ⟨⟨fun t=>G (k t),G.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,fun t e=>center (k t) e,fun t=>law (k t)⟩
  · exact ⟨1,zero_lt_one,fun w hw=>(non ⟨w,hw⟩).elim⟩
end

section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){K:Set E3}(compact:IsCompact K)(regular:∀w∈K,w∉D.P):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∃r>0,∀w∈K,∀y∈D.L\D.P,dist y w<r→0<H y→H y<r→¬IsFlatBlowdownPlane D.atlas n (H y)→
      ∃U∈𝓝 y,InjOn P (U∩D.L):=by
  intro P H
  obtain ⟨r,rp,graph⟩:=D.a_compact_regular_face_window_has_one_common_radius_for_all_sufficiently_low_exact_positive_leaf_graphs_with_uniform_two_sided_height_control flat compact regular
  refine ⟨r,rp,?_⟩
  intro w wK y yr near yp low gap
  obtain ⟨G,g0,law⟩:=graph w wK y yr near yp low
  let A:=D.atlas
  let M:=IntrinsicBlowdownLeaf A y
  let _:=A.intrinsicLeafTopology yr
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=y)
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  have ng:¬IsFlatBlowdownPlane A n (inner ℝ y n):=by rwa [←real_inner_comm y n]
  obtain ⟨single,_,⟨F⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.shrinks A D.singular D.regular D.hits D.outside N nc nu no flat yr ng
  have emb:=A.single_leaf_position_isEmbedding D.finer yr (fun z hz=>D.regular z hz.2) D.hits N nc nu no single
  let V:=ball (0:ℂ) r
  let tr(z:V):ball (P y) r:=⟨z.val+P y,by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using (show z.val∈ball (0:ℂ) r from z.property)⟩
  have tc:Continuous tr:=(continuous_subtype_val.add_const (P y)).subtype_mk _
  let g(z:V):M:=⟨G (tr z),(law (tr z)).1⟩
  have gc:Continuous g:=emb.continuous_iff.mpr (G.continuous.comp tc)
  have gi:Injective g:=by
    intro u v eq
    have p:=congrArg (fun q:M=>P (X q)) eq
    change P (G (tr u))=P (G (tr v)) at p
    rw [(law _).2.1,(law _).2.1] at p
    exact Subtype.ext (add_right_cancel p)
  let e:V≃ₜℂ:=(cm1OpenDiskHomeomorphUnitBall rp).trans cm1BallHomeomorphComplex
  let f:=F.symm ∘ g ∘ e.symm
  have fOpen:=a_continuous_injection_of_the_complex_plane_is_an_open_embedding f (F.symm.continuous.comp (gc.comp e.symm.continuous)) (F.symm.injective.comp (gi.comp e.symm.injective))
  have rearrange:g=F ∘ f ∘ e:=by funext t;simp [f]
  have og:IsOpenEmbedding g:=rearrange ▸ F.isOpenEmbedding.comp (fOpen.comp e.isOpenEmbedding)
  let seed:M:=⟨y,A.mem_leaf_self _⟩
  have sm:seed∈range g:=by
    let zero:V:=⟨0,mem_ball_self rp⟩
    exact ⟨zero,emb.injective (g0 (tr zero) (by change P y=0+P y;simp))⟩
  have nb:range g∈𝓝 seed:=og.isOpen_range.mem_nhds sm
  rw [emb.isInducing.nhds_eq_comap] at nb
  obtain ⟨W,wn,sub⟩:=Filter.mem_comap.mp nb
  have repel:y∉closure (D.L\A.leaf y):=fun acc=>single y (A.mem_leaf_self y) (accumulating_leaves_force_actual_double_normal_sheets D.finer A yr (D.regular y yr.2) D.hits N nc nu no acc)
  let U:=W∩(closure (D.L\A.leaf y))ᶜ
  refine ⟨U,inter_mem wn (isClosed_closure.isOpen_compl.mem_nhds repel),?_⟩
  have lift(v:E3)(hv:v∈U∩D.L):∃t:V,G (tr t)=v:=by
    have own:v∈A.leaf y:=by
      by_contra out
      exact hv.1.2 (subset_closure ⟨hv.2,out⟩)
    let q:M:=⟨v,own⟩
    obtain ⟨t,inside⟩:=sub (show X q∈W from hv.1.1)
    exact ⟨t,congrArg X inside⟩
  intro i hi j hj eq
  obtain ⟨u,rfl⟩:=lift i hi
  obtain ⟨v,rfl⟩:=lift j hj
  rw [(law _).2.1,(law _).2.1] at eq
  exact congrArg G (Subtype.ext eq)
end

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.over_every_compact_regular_central_face_piece_the_projection_is_locally_injective_on_the_whole_primary_support_at_every_sufficiently_low_positive_nonflat_seed
