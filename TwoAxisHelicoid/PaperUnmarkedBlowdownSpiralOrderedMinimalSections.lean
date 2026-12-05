import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralDescendingTurns
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
section
set_option maxHeartbeats 1250000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_sufficiently_shallow_nonflat_primary_seed_starts_one_joint_actual_leaf_section_on_the_entire_infinite_exterior_logarithmic_strip_of_any_prescribed_finite_angular_width_with_square_root_height_growth
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {V:ℝ}(vp:0<V):
    let P:=concentrationPlaneProjection flat.1
    ∃C:ℝ,0<C ∧ ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃F:C(Ici (0:ℝ)×Icc (-V) V,E3),F ((⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl⟩:Ici (0:ℝ)),⟨0,neg_nonpos.mpr vp.le,vp.le⟩)=y ∧
        ∀u,F u∈D.atlas.leaf y ∧ P (F u)=Complex.exp ((u.1.val:ℂ)+(u.2.val:ℂ)*I)*P y ∧
          inner ℝ (F u) n∈Ioc (0:ℝ) (C*Real.exp (u.1.val/2)*inner ℝ y n) := by
  intro P
  obtain ⟨L,lp,supply⟩:=at_all_exterior_radii_the_logarithmic_patches_of_one_fixed_sufficiently_shallow_primary_seed_match_on_their_whole_shared_angular_edges D flat normal
  obtain ⟨B,bp,d,dp,draw⟩:=supply V vp
  let C:=minimalGraphSeparationHarnackConstant^2*Real.exp ((L+V)/4)
  have cp:0<C:=mul_pos (sq_pos_of_pos (zero_lt_one.trans_le sector_harnack_constant_one_le)) (Real.exp_pos _)
  refine ⟨C,cp,B,bp,d,dp,?_⟩
  intro y yr far nf low
  obtain ⟨G,gy,match',data⟩:=draw y yr far nf low
  let J:=Icc (-V) V
  let φ:unitInterval×J→ℂ:=fun p=>((p.1.val*L:ℝ):ℂ)+(p.2.val:ℂ)*I
  have cφ:Continuous φ:=(Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_const)
  have inK(p:unitInterval×J):φ p∈closedBall (0:ℂ) (L+V):=by
    rw [mem_closedBall,dist_zero_right]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg p.1.property.1 lp.le),norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left lp.le p.1.property.2) (abs_le.mpr p.2.property)
  let γ(j:ℕ):C(unitInterval×J,E3):=⟨fun p=>G j (φ p),(data j).1.comp_continuous cφ inK⟩
  have seam(j:ℕ)(v:J):γ j (1,v)=γ (j+1) (0,v):=by
    simpa [γ,φ] using match' j v.val v.property
  obtain ⟨H,records⟩:=glue_continuous_halfline_strips γ seam
  let half:=Ici (0:ℝ)
  let time:half→half:=fun r=>⟨r.val/L,div_nonneg r.property lp.le⟩
  have ct:Continuous time:=Continuous.subtype_mk (continuous_subtype_val.div_const L) _
  let F:C(half×J,E3):=⟨fun p=>H (time p.1,p.2),H.continuous.comp ((ct.comp continuous_fst).prodMk continuous_snd)⟩
  let z:J:=⟨0,neg_nonpos.mpr vp.le,vp.le⟩
  refine ⟨F,?_,?_⟩
  · have eq:=records 0 0 z
    simpa [F,time,γ,φ,z] using eq.trans (show γ 0 (0,z)=y by simpa [γ,φ,z] using gy)
  intro p
  let r:=p.1.val/L
  have rp:0≤r:=div_nonneg p.1.property lp.le
  let j:=⌊r⌋₊
  let u:unitInterval:=⟨r-j,sub_nonneg.mpr (Nat.floor_le rp),by linarith only [Nat.lt_floor_add_one r]⟩
  have exactr:(j:ℝ)+u.val=r:=by dsimp only [u];ring
  have hrs:((j:ℝ)+u.val)*L=p.1.val:=by rw [exactr];exact div_mul_cancel₀ _ lp.ne'
  have value:F p=G j (φ (u,p.2)):=by
    change H (time p.1,p.2)=_
    have eq:time p.1=⟨(j:ℝ)+u.val,add_nonneg j.cast_nonneg u.property.1⟩:=Subtype.ext exactr.symm
    rw [eq];exact records j u p.2
  obtain ⟨leaf,proj,pos,upper⟩:=(data j).2 _ (inK (u,p.2))
  rw [value]
  refine ⟨leaf,?_,pos,?_⟩
  · rw [proj,←Complex.exp_add]
    congr 2
    change ((u.val*L:ℝ):ℂ)+(p.2.val:ℂ)*I+(j:ℂ)*(L:ℂ)=(p.1.val:ℂ)+(p.2.val:ℂ)*I
    rw [←hrs]
    push_cast
    ring
  · have tab:‖φ (u,p.2)‖≤L+V:=by simpa only [mem_closedBall,dist_zero_right] using inK (u,p.2)
    have cmp:minimalGraphSeparationHarnackConstant^2*Real.exp (‖φ (u,p.2)‖/4) ≤ C:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [tab])) (sq_nonneg _)
    have powers:(Real.exp (L/2))^j ≤ Real.exp (p.1.val/2):=by
      rw [←Real.exp_nat_mul,Real.exp_le_exp,←hrs]
      nlinarith only [mul_nonneg u.property.1 lp.le]
    exact upper.trans (mul_le_mul_of_nonneg_right (mul_le_mul cmp powers (by positivity) cp.le) low.1.le)
end

section
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_given_low_actual_physical_full_turn_on_a_nonflat_primary_leaf_extends_to_all_exterior_radii_with_square_root_height_control_and_preserves_its_whole_marked_initial_arc
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∃C>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
      ∀{R k:ℝ},B<R → |k|=2*Real.pi → ∀γ:C(unitInterval,E3),
      (∀t,γ t∈D.atlas.leaf x ∧ P (γ t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ)) →
      ¬IsFlatBlowdownPlane D.atlas n (h (γ 0)) → h (γ 0)∈Ioo (0:ℝ) (d*R) →
      ∃G:C(Ici (0:ℝ)×unitInterval,E3),(∀t,G (⟨0,show 0≤(0:ℝ) from le_rfl⟩,t)=γ t) ∧
        ∀u t,G (u,t)∈D.atlas.leaf x ∧ P (G (u,t))=Complex.exp ((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)*(R:ℂ) ∧
          h (G (u,t))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (γ 0)):=by
  intro P h
  let U:=Ici (0:ℝ)
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨B₁,b₁,d₁,d₁p,match'⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=unitInterval) D flat normal P split
  let V:=2*Real.pi
  have vp:0<V:=mul_pos zero_lt_two Real.pi_pos
  obtain ⟨C,cp,B₂,b₂,d₂,d₂p,draw⟩:=every_sufficiently_shallow_nonflat_primary_seed_starts_one_joint_actual_leaf_section_on_the_entire_infinite_exterior_logarithmic_strip_of_any_prescribed_finite_angular_width_with_square_root_height_growth D flat normal vp
  let d:=min d₂ (d₁/C)
  refine ⟨max B₁ B₂,(b₁.trans_le (le_max_left _ _)),d,lt_min d₂p (div_pos d₁p cp),C,cp,?_⟩
  intro x xr nf R k far ak γ arc gn height
  have rp:0<R:=(b₁.trans_le (le_max_left _ _)).trans far
  have p0:P (γ 0)=(R:ℂ):=by simpa using (arc 0).2
  have nr:‖P (γ 0)‖=R:=by rw [p0,Complex.norm_real,Real.norm_of_nonneg rp.le]
  have reg:=D.atlas.leaf_subset_regular xr (arc 0).1
  have eq:D.atlas.leaf (γ 0)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun e=>Set.disjoint_left.mp e (D.atlas.mem_leaf_self _) (arc 0).1
  have low:h (γ 0)<d₂*R:=height.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) rp.le)
  have cap:C*h (γ 0)<d₁*R:=by
    have v:=height.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) rp.le)
    change h (γ 0)<d₁/C*R at v
    have r:d₁/C*R=d₁*R/C:=by ring
    rw [r] at v
    simpa only [mul_comm C] using (lt_div_iff₀ cp).mp v
  obtain ⟨F,seed,all⟩:=draw (γ 0) reg (by rw [nr];exact (le_max_right _ _).trans_lt far) gn (by rw [nr];exact ⟨height.1,low⟩)
  let θ(t:unitInterval):Icc (-V) V:=⟨k*t.val,abs_le.mp (by rw [abs_mul,abs_of_nonneg t.property.1,ak];exact mul_le_of_le_one_right vp.le t.property.2)⟩
  have ct:Continuous θ:=Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  let G:C(U×unitInterval,E3):=⟨fun p=>F (p.1,θ p.2),F.continuous.comp (continuous_fst.prodMk (ct.comp continuous_snd))⟩
  have field(u:U)(t:unitInterval):G (u,t)∈D.atlas.leaf x ∧ P (G (u,t))=Complex.exp ((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)*(R:ℂ) ∧
      h (G (u,t))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (γ 0)):=by
    obtain ⟨m,p,l⟩:=all (u,θ t)
    exact ⟨eq ▸ m,p.trans (congrArg _ p0),l⟩
  let z:U:=⟨0,show 0≤(0:ℝ) from le_rfl⟩
  let f:C(unitInterval,E3):=⟨fun t=>G (z,t),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have p(t:unitInterval):P (f t)=P (γ t):=by simpa [f,z,(arc t).2] using (field z t).2.1
  have wz(t:unitInterval):R≤‖f t‖:=by
    have r:‖P (f t)‖=R:=by rw [p,(arc t).2,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le];simp
    exact r ▸ (concentrationPlaneProjection_properties flat.1).2.2.1 (f t)
  have start:f 0=γ 0:=by simpa [f,G,z,θ] using seed
  refine ⟨G,match' x xr nf f γ (fun t=>(field z t).1) (fun t=>(arc t).1) (fun t=>?_) p 0 start,field⟩
  have ht:h (f t)≤C*h (γ 0):=by simpa [z,f] using (field z t).2.2.2
  exact ⟨((le_max_left _ _).trans_lt far).trans_le (wz t),by
    rw [abs_of_pos (show 0<h (f t) from (field z t).2.2.1)]
    exact (ht.trans_lt cap).trans_le (mul_le_mul_of_nonneg_left (wz t) d₁p.le)⟩
end

section
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem any_prescribed_sufficiently_low_descending_sequence_of_genuine_full_angular_turns_extends_as_a_coherent_strictly_ordered_family_of_marked_exterior_strips
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∃C>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
    ∀{R k:ℝ},B<R → |k|=2*Real.pi → ∀γ:ℕ→C(unitInterval,E3),
     (∀i t,γ i t∈D.atlas.leaf x ∧ P (γ i t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ)) →
     (∀i,γ i 1=γ (i+1) 0 ∧ h (γ (i+1) 0)<h (γ i 0)) →
     (∀i,¬IsFlatBlowdownPlane D.atlas n (h (γ i 0)) ∧ h (γ i 0)∈Ioo (0:ℝ) (d*R)) →
     ∃G:ℕ→C(Ici (0:ℝ)×unitInterval,E3),(∀i t,G i (⟨0,show 0≤(0:ℝ) from le_rfl⟩,t)=γ i t) ∧
      (∀i u,G i (u,1)=G (i+1) (u,0)) ∧ ∀i u t,G i (u,t)∈D.atlas.leaf x ∧
       P (G i (u,t))=Complex.exp ((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)*(R:ℂ) ∧
       h (G i (u,t))∈Ioc (0:ℝ) (C*Real.exp (u.val/2)*h (γ i 0)) ∧ h (G (i+1) (u,t))<h (G i (u,t)):=by
  intro P h
  let _ :PreconnectedSpace (Ici (0:ℝ)):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨B₀,b₀,d₀,d₀p,C,cp,draw⟩:=every_given_low_actual_physical_full_turn_on_a_nonflat_primary_leaf_extends_to_all_exterior_radii_with_square_root_height_control_and_preserves_its_whole_marked_initial_arc D flat normal
  obtain ⟨B₁,b₁,d₁,d₁p,match'⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=Ici (0:ℝ)) D flat normal P split
  obtain ⟨B₂,b₂,d₂,d₂p,order⟩:=on_every_connected_parameter_set_two_true_nonflat_primary_lifts_with_identical_plane_projection_preserve_the_strict_height_order_of_any_mark_in_a_single_exterior_transverse_cone (T:=Ici (0:ℝ)×unitInterval) D flat normal
  let D₀:=min d₁ d₂
  have pos:0<D₀:=lt_min d₁p d₂p
  let d:=min d₀ (D₀/C)
  refine ⟨max B₀ (max B₁ B₂),b₀.trans_le (le_max_left _ _),d,lt_min d₀p (div_pos pos cp),C,cp,?_⟩
  intro x xr nf R k far ak γ arc seq low
  have b0:B₀<R:=(le_max_left _ _).trans_lt far
  have b1:B₁<R:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt far
  have b2:B₂<R:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt far
  have rp:=b₀.trans b0
  have input(i:ℕ):h (γ i 0)∈Ioo (0:ℝ) (d₀*R):=⟨(low i).2.1,(low i).2.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) rp.le)⟩
  choose G start spec using fun i=>draw x xr nf b0 ak (γ i) (arc i) (low i).1 (input i)
  have wide(i:ℕ)(u:Ici (0:ℝ))(t:unitInterval):Real.exp u.val*R≤‖G i (u,t)‖:=by
    have nr:‖P (G i (u,t))‖=Real.exp u.val*R:=by rw [(spec i u t).2.1,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le];simp
    exact nr ▸ (concentrationPlaneProjection_properties flat.1).2.2.1 _
  have range'(i:ℕ)(u:Ici (0:ℝ))(t:unitInterval):R≤‖G i (u,t)‖:=(le_mul_of_one_le_left rp.le (Real.one_le_exp u.property)).trans (wide i u t)
  have cap(i:ℕ):C*h (γ i 0)<D₀*R:=by
    have z:=(low i).2.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) rp.le)
    change h (γ i 0)<D₀/C*R at z
    rw [show D₀/C*R=D₀*R/C by ring] at z
    simpa only [mul_comm C] using (lt_div_iff₀ cp).mp z
  have shallow(i:ℕ)(u:Ici (0:ℝ))(t:unitInterval):|h (G i (u,t))|<D₀*‖G i (u,t)‖:=by
    rw [abs_of_pos (spec i u t).2.2.1]
    calc
      _≤C*Real.exp (u.val/2)*h (γ i 0):=(spec i u t).2.2.2
      _=(C*h (γ i 0))*Real.exp (u.val/2):=by ring
      _<(D₀*R)*Real.exp (u.val/2):=mul_lt_mul_of_pos_right (cap i) (Real.exp_pos _)
      _≤(D₀*R)*Real.exp u.val:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (half_le_self u.property)) (mul_nonneg pos.le rp.le)
      _=D₀*(Real.exp u.val*R):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (wide i u t) pos.le
  let z:Ici (0:ℝ):=⟨0,show 0≤(0:ℝ) from le_rfl⟩
  refine ⟨G,start,?_,?_⟩
  · intro i
    let row(j:ℕ)(t:unitInterval):C(Ici (0:ℝ),E3):=⟨fun u=>G j (u,t),(G j).continuous.comp (continuous_id.prodMk continuous_const)⟩
    have pr(u:Ici (0:ℝ)):P (row i 1 u)=P (row (i+1) 0 u):=by
      have eq(t:unitInterval)(j:ℕ):P (row j t u)=Complex.exp (u.val:ℂ)*P (γ j t):=by rw [show P (row j t u)=_ from (spec j u t).2.1,(arc j t).2,Complex.exp_add,mul_assoc]
      rw [eq,eq,(seq i).1]
    exact match' x xr nf (row i 1) (row (i+1) 0) (fun u=>(spec _ u _).1) (fun u=>(spec _ u _).1) (fun u=>⟨b1.trans_le (range' _ u _),(shallow _ u _).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩) pr z (((start _ _).trans (seq i).1).trans (start _ _).symm)
  · intro i u t
    refine ⟨(spec i u t).1,(spec i u t).2.1,(spec i u t).2.2,?_⟩
    apply order x xr nf (G (i+1)) (G i) _ (z,0) (u,t) _
    · intro p
      exact ⟨(spec _ _ _).1,(spec _ _ _).1,(spec _ _ _).2.1.trans (spec _ _ _).2.1.symm,b2.trans_le (range' _ _ _),(shallow _ _ _).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))⟩
    · change h (G (i+1) (z,0))<h (G i (z,0))
      rw [show G (i+1) (z,0)=_ from start _ _,show G i (z,0)=_ from start _ _]
      exact (seq i).2
end

section
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff

theorem on_every_fixed_nonflat_positive_gap_leaf_one_genuine_global_conformal_disk_and_one_holomorphic_height_have_dense_finite_regular_joint_contacts_on_its_exact_zero_height_plane
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n x:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)
    (gap:∀d∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n d):
    ∃(j:RiemannUnitDisk≃ₜ(D.atlas.leaf x))(Z:ℂ→E3)(F:ℂ→ℂ),(∀w,(j w:E3)=Z (w:ℂ)) ∧
      (∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) n) ∧
      ∀b:ℝ,∀d>0,∃v:ℝ,|v-b|<d ∧ ∃w∈D.L\D.P,inner ℝ w n=0 ∧
        (w,(⟨0,v⟩:ℂ))∈closure ((fun z=>(Z z,F z)) '' complexUnitDisk):=by
  have nf:=gap _ ⟨xp,le_rfl⟩
  by_cases bound:∃H:ℝ,∀q∈D.atlas.leaf x,|inner ℝ q n|≤H
  · obtain ⟨u,_,v,_,fu,_,miss,j,Z,F,eq,geo,an,rep,full,contact⟩:=the_regular_spatial_contacts_of_every_bounded_nonflat_leaf_of_an_unmarked_original_blowdown_are_dense_in_both_conjugate_face_lines s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr nf bound
    let origin:=j.symm ⟨x,D.atlas.mem_leaf_self x⟩
    have xeq:Z (origin:ℂ)=x:=(eq origin).symm.trans (congrArg Subtype.val (j.apply_symm_apply _))
    have member:F (origin:ℂ)∈closure (F '' complexUnitDisk):=subset_closure (mem_image_of_mem F origin.property)
    rw [full] at member
    change (F (origin:ℂ)).re∈Icc (inner ℝ u n) (inner ℝ v n) at member
    rw [rep _ origin.property,xeq] at member
    have zero:inner ℝ u n=0:=by
      apply le_antisymm
      · by_contra! gt
        exact gap _ ⟨gt,member.1⟩ fu
      · by_contra! lt
        exact miss _ ⟨lt,xp.trans_le member.2⟩ flat
    refine ⟨j,Z,F,eq,geo,an,rep,?_⟩
    exact contact 0 (Or.inl zero.symm)
  · have unbounded:∀H:ℝ,∃q∈D.atlas.leaf x,H < inner ℝ q n:=by
      have positive:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
      intro H
      by_contra! fail
      exact bound ⟨H,fun q hq=>by rw [abs_of_pos (positive q hq)];exact fail q hq⟩
    obtain ⟨c,cp,cx,fc,_,_,j,Z,F,eq,geo,an,rep,_,contact⟩:=any_nonflat_actual_leaf_unbounded_above_has_a_highest_genuine_plane_and_dense_finite_joint_contacts_at_regular_points_of_that_plane s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr nf unbounded
    have zero:c=0:=le_antisymm (le_of_not_gt (fun gt=>gap _ ⟨gt,cx.le⟩ fc)) cp
    exact ⟨j,Z,F,eq,geo,an,rep,zero ▸ contact⟩
end

section
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped RealInnerProductSpace Topology ContDiff

theorem low_seeds_of_one_fixed_primary_leaf_at_any_regular_face_point_give_uniform_exact_projected_graphs_preserving_their_global_conjugate_up_to_a_quarter_of_the_seed_height
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){w x:E3}(regular:w∉D.P)(xr:x∈D.L\D.P)
    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(emb:Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)))
    (ran:range (fun v:complexUnitDisk=>Z (v:ℂ))=D.atlas.leaf x)
    (geo:∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)(rep:∀v∈complexUnitDisk,(F v).re=inner ℝ n (Z v) ∧ (F v).im=φ (Z v)):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∃η ρ δ:ℝ,0<η ∧ 0<ρ ∧ 0<δ ∧ ∀y∈D.atlas.leaf x,dist y w<η→0<H y→H y<δ→
      ∃G:C(ball (P y) ρ,E3),(∀z,P y=z.val→G z=y) ∧
        ∀z,G z∈D.atlas.leaf x ∧ P (G z)=z.val ∧ H y/2≤H (G z) ∧ H (G z)≤2*H y ∧ |φ (G z)-φ y|≤H y/4:=by
  intro P H
  obtain ⟨η,R,m,B,ep,rp,rsmall,mp,_,charts⟩:=raw_regular_leaves_have_uniform_embedded_closed_disks D.finer D.atlas regular (D.regular w regular) D.hits D.outside
  let ρ:=m*(R/256)/2
  let δ:=m*R/128
  have posρ:0<ρ:=by dsimp [ρ];positivity
  have posδ:0<δ:=by dsimp [δ];positivity
  refine ⟨η,ρ,δ,ep,posρ,posδ,?_⟩
  intro y yl near hp low
  have yr:=D.atlas.leaf_subset_regular xr yl
  have own:D.atlas.leaf y=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint y x).resolve_right (fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) yl)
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
  have patch(z:ℂ)(hz:z∈ball (0:ℂ) R):ContDiffAt ℝ ∞ X z ∧ (inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖) ∧ Injective (fderiv ℝ X z):=by
    have within:=dom (ball_subset_closedBall hz)
    have dd:=(Q.analytic z within).differentiableAt
    have eq:fderiv ℝ X z=coordinateToEuclidean.comp (fderiv ℝ Q.position z):=(coordinateToEuclidean.hasFDerivAt.comp z dd.hasFDerivAt).fderiv
    have dots:=(conformalCoordinateDerivatives_iff_dot dd).mp (Q.conformal z within)
    refine ⟨(coordinateToEuclidean.analyticAt _ |>.comp (Q.analytic z within)).contDiffAt,?_,?_⟩
    · rw [eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
      refine ⟨(coordinate_euclidean_inner _ _).trans dots.2,?_⟩
      have lengths:=dots.1
      rw [←coordinate_euclidean_inner,←coordinate_euclidean_inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at lengths
      nlinarith only [lengths,norm_nonneg (coordinateToEuclidean (fderiv ℝ Q.position z 1)),norm_nonneg (coordinateToEuclidean (fderiv ℝ Q.position z I))]
    · rw [eq]
      exact surfaceCartesianEquiv.symm.injective.comp (Q.regular z within)
  have osc:=the_oscillation_of_one_physical_conjugate_on_a_small_conformal_plaque_of_a_genuine_positive_leaf_is_controlled_by_its_actual_central_height Z F H φ emb geo an rep X rp
    (fun z hz=>ran ▸ own ▸ leaf z (ball_subset_closedBall hz)) patch harmonic (fun z hz=>positive _ (leaf z (ball_subset_closedBall hz)))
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
    exact ⟨own ▸ leaf _ (sub inDisk),inj,(congrArg (fun v=>H v/2) x0.symm).le.trans lo,hi.trans_eq (congrArg (fun v=>2*H v) x0),by change |φ (X (T (k z)))-φ y|≤H y/4; rw [←x0]; exact osc _ inDisk⟩
end

section
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff

theorem every_finite_joint_contact_label_of_one_fixed_physical_leaf_with_the_regular_central_plane_is_revisited_on_every_prescribed_regular_exact_fiber
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n x:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)
    (Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(emb:Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)))
    (ran:range (fun v:complexUnitDisk=>Z (v:ℂ))=D.atlas.leaf x)
    (geo:∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)(rep:∀v∈complexUnitDisk,(F v).re=inner ℝ n (Z v) ∧ (F v).im=φ (Z v)):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let Λ:=D.atlas.leaf x
    let C:=closure ((fun y:E3=>(y,φ y)) '' Λ)
    ∀v:ℝ,(∃w∉D.P,H w=0 ∧ (w,v)∈C)→∀y∉D.P,H y=0→∃q:ℕ→E3,
        (∀i,q i∈Λ ∧ P (q i)=P y) ∧ Tendsto q atTop (𝓝 y) ∧ Tendsto (φ ∘ q) atTop (𝓝 v):=by
  intro P H Λ C v
  have positive:∀w∈Λ,0<H w:=by
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
    intro w hw
    change 0 < inner ℝ n w
    rw [real_inner_comm]
    exact all _ hw
  obtain ⟨p,q,holes⟩:=every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat
  have finite:(D.P∩{w:E3|H w=0}).Finite:=by
    apply (show ({0,p,q}:Set E3).Finite by simp).subset
    intro w hw
    have wh:inner ℝ w n=0:=(real_inner_comm n w).trans hw.2
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using holes w hw.1 wh
  apply a_joint_conjugate_contact_with_any_regular_point_of_a_finitely_punctured_plane_propagates_to_every_regular_exact_fiber_of_that_plane flat.1 Λ D.P φ v finite
  intro w reg height joint
  obtain ⟨η,ρ,δ,ep,rp,dp,charts⟩:=D.low_seeds_of_one_fixed_primary_leaf_at_any_regular_face_point_give_uniform_exact_projected_graphs_preserving_their_global_conjugate_up_to_a_quarter_of_the_seed_height flat reg xr Z F φ emb ran geo an rep
  refine ⟨ρ,rp,uniform_low_projection_charts_with_conjugate_error_proportional_to_seed_height_propagate_each_joint_contact_to_all_neighboring_exact_fibers flat.1 Λ φ ep dp joint height positive ?_⟩
  intro p pl near ph low u inside
  obtain ⟨G,_,proj⟩:=charts p pl near ph low
  let b:ball (P p) ρ:=⟨u,inside⟩
  obtain ⟨land,eq,_,bound,diff⟩:=proj b
  exact ⟨G b,land,eq,bound,diff⟩
end

section
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff

theorem one_genuine_global_physical_conjugate_of_each_fixed_positive_primary_gap_leaf_has_every_real_number_as_a_cluster_value_on_every_prescribed_regular_exact_bottom_fiber
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n x:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)
    (gap:∀d∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n d):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    let Λ:=D.atlas.leaf x
    ∃(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun v:complexUnitDisk=>Z (v:ℂ)) ∧ range (fun v:complexUnitDisk=>Z (v:ℂ))=Λ ∧
      (∀v∈complexUnitDisk,HarmonicAt Z v ∧ (inner ℝ (fderiv ℝ Z v 1) (fderiv ℝ Z v I)=0 ∧ ‖fderiv ℝ Z v 1‖=‖fderiv ℝ Z v I‖) ∧ Injective (fderiv ℝ Z v)) ∧
      AnalyticOnNhd ℂ F complexUnitDisk ∧ (∀v∈complexUnitDisk,(F v).re=H (Z v) ∧ (F v).im=φ (Z v)) ∧ ContinuousOn φ Λ ∧
      ∀v:ℝ,∀y∉D.P,H y=0→∃q:ℕ→E3,(∀i,q i∈Λ ∧ P (q i)=P y) ∧ Tendsto q atTop (𝓝 y) ∧ Tendsto (φ ∘ q) atTop (𝓝 v):=by
  classical
  intro P H Λ
  obtain ⟨j,Z,F,eq,geo,an,realPart,full⟩:=D.on_every_fixed_nonflat_positive_gap_leaf_one_genuine_global_conformal_disk_and_one_holomorphic_height_have_dense_finite_regular_joint_contacts_on_its_exact_zero_height_plane flat xr xp gap
  let A:complexUnitDisk→E3:=fun w=>Z (w:ℂ)
  have maps:(fun w:RiemannUnitDisk=>Z (w:ℂ))=Subtype.val ∘ j:=funext fun w=>(eq w).symm
  have emb:Topology.IsEmbedding A:=by
    change Topology.IsEmbedding (fun w:RiemannUnitDisk=>Z (w:ℂ))
    rw [maps]
    exact Topology.IsEmbedding.subtypeVal.comp j.isEmbedding
  have ran:range A=Λ:=by
    change range (fun w:RiemannUnitDisk=>Z (w:ℂ))=_
    rw [maps,Set.range_comp,j.surjective.range_eq,image_univ,Subtype.range_val]
  let _ : Nonempty complexUnitDisk:=⟨⟨0,by simp [complexUnitDisk]⟩⟩
  let param:E3→complexUnitDisk:=invFun A
  let φ(y:E3):ℝ:=(F (param y:ℂ)).im
  have right(y:E3)(inLeaf:y∈Λ):A (param y)=y:=invFun_eq (show y∈range A from by rw [ran]; exact inLeaf)
  have cp:Continuous (fun y:Λ=>param y.val):=emb.continuous_iff.mpr (by
    rw [show (A ∘ fun y:Λ=>param y.val)=Subtype.val from funext fun y=>right _ y.property]
    exact continuous_subtype_val)
  have cf:ContinuousOn (Complex.imCLM ∘ F) complexUnitDisk:=Complex.continuous_im.comp_continuousOn an.continuousOn
  have cont:ContinuousOn φ Λ:=continuousOn_iff_continuous_domRestrict.mpr ((continuousOn_iff_continuous_domRestrict.mp cf).comp cp)
  have rep(w:ℂ)(hw:w∈complexUnitDisk):(F w).re=H (Z w) ∧ (F w).im=φ (Z w):=by
    have leg:Z w∈Λ:=ran ▸ mem_range_self (f:=A) (⟨w,hw⟩:complexUnitDisk)
    have id:param (Z w)=⟨w,hw⟩:=emb.injective (right _ leg)
    refine ⟨(realPart w hw).trans (real_inner_comm n (Z w)),?_⟩
    simp only [φ,id]
  let C:=closure ((fun y:E3=>(y,φ y)) '' Λ)
  have reach:=D.every_finite_joint_contact_label_of_one_fixed_physical_leaf_with_the_regular_central_plane_is_revisited_on_every_prescribed_regular_exact_fiber flat xr xp Z F φ emb ran geo an rep
  have dense(b:ℝ)(d:ℝ)(dp:0<d):∃v:ℝ,|v-b|<d ∧ ∃w∉D.P,H w=0 ∧ (w,v)∈C:=by
    obtain ⟨v,dist,w,regW,wh,joint⟩:=full b d dp
    obtain ⟨seq,inside,lim⟩:=mem_closure_iff_seq_limit.mp joint
    choose u hu id using inside
    have cl:Tendsto (fun i=>(Z (u i),F (u i))) atTop (𝓝 (w,(⟨0,v⟩:ℂ))):=lim.congr (fun i=>(id i).symm)
    have cfst:Tendsto (fun i=>Z (u i)) atTop (𝓝 w):=continuous_fst.continuousAt.tendsto.comp cl
    have cim:Tendsto (fun i=>(F (u i)).im) atTop (𝓝 v):=Complex.continuous_im.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp cl)
    refine ⟨v,dist,w,regW.2,?_,?_⟩
    · change inner ℝ n w=0
      rw [real_inner_comm];exact wh
    · apply mem_closure_of_tendsto (cfst.prodMk_nhds cim)
      exact .of_forall fun i=>⟨Z (u i),ran ▸ mem_range_self (f:=A) (⟨u i,hu i⟩:complexUnitDisk),Prod.ext rfl (rep _ (hu i)).2.symm⟩
  refine ⟨Z,F,φ,emb,ran,geo,an,rep,cont,?_⟩
  intro v y yr zero
  let B:Set ℝ:={b:ℝ|(y,b)∈C}
  have closed:IsClosed B:=isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  have mem:v∈B:=by
    rw [←closed.closure_eq]
    rw [Metric.mem_closure_iff]
    intro d dp
    obtain ⟨b,bd,seen⟩:=dense v d dp
    obtain ⟨q,qm,qc,qf⟩:=reach b seen y yr zero
    refine ⟨b,?_,?_⟩
    · exact mem_closure_of_tendsto (qc.prodMk_nhds qf) (.of_forall fun i=>mem_image_of_mem _ (qm i).1)
    · simpa only [Real.dist_eq,abs_sub_comm] using bd
  exact reach v ⟨y,yr,zero,mem⟩ y yr zero
end

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.one_genuine_global_physical_conjugate_of_each_fixed_positive_primary_gap_leaf_has_every_real_number_as_a_cluster_value_on_every_prescribed_regular_exact_bottom_fiber
