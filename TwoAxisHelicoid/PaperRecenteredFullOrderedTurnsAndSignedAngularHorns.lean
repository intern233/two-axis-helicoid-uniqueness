import TwoAxisHelicoid.PaperRecenteredInfiniteChainsOfPhysicalSections
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit

section
set_option maxHeartbeats 1250000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_sufficiently_shallow_nonflat_primary_seed_starts_one_joint_actual_leaf_section_on_the_entire_infinite_exterior_logarithmic_strip_of_any_prescribed_finite_angular_width_with_square_root_height_growth
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {V:ℝ}(vp:0<V):
    let P:=concentrationPlaneProjection flat.1
    ∃C:ℝ,0<C ∧ ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬D.flatPlane n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃F:C(Ici (0:ℝ)×Icc (-V) V,E3),F ((⟨(0:ℝ),show (0:ℝ)≤0 from le_rfl⟩:Ici (0:ℝ)),⟨0,neg_nonpos.mpr vp.le,vp.le⟩)=y ∧
        ∀u,F u∈D.leaf y ∧ P (F u)=Complex.exp ((u.1.val:ℂ)+(u.2.val:ℂ)*I)*P y ∧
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
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem any_prescribed_genuine_descending_exterior_log_spiral_continues_to_the_union_of_its_full_descending_quadrant_and_a_two_sided_quadratic_horn_with_strict_full_turn_separation
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
    ∀{R ε k:ℝ},B<R → ε∈Ioo (0:ℝ) d → k≠0 → Complex.exp ((k:ℂ)*I)=1 → ∀Y:C(ℂ,E3),
    (∀z,Y z∈D.leaf x) → (∀z:ℂ,0≤z.re → 0≤z.im/k →
      P (Y z)=Complex.exp z*(R:ℂ) ∧ 0<h (Y (z+k • I)) ∧ h (Y (z+k • I))<h (Y z) ∧ h (Y z)≤ε*R*Real.exp (z.re/2)) →
    ∃E:ℂ→E3,ContinuousOn E (primarySignedAngularDomain L k) ∧
      ∀z∈primarySignedAngularDomain L k,E z∈D.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧
       h (E z)∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8)) ∧ (0≤z.im/k → E z=Y z) ∧ h (E (z+k • I))<h (E z):=by
  classical
  intro P h
  obtain ⟨L,lp,B,bp,d,dp,horn⟩:=every_genuine_square_root_shallow_radial_ray_on_a_nonflat_primary_leaf_extends_on_one_whole_open_two_sided_quadratic_angular_horn_with_unique_physical_vertical_continuations D flat normal
  obtain ⟨S,sp,κ,κp,ord⟩:=on_every_connected_parameter_set_two_true_nonflat_primary_lifts_with_identical_plane_projection_preserve_the_strict_height_order_of_any_mark_in_a_single_exterior_transverse_cone (T:=unitInterval) D flat normal
  refine ⟨L,lp,max B S,bp.trans_le (le_max_left _ _),min d κ,lt_min dp κp,?_⟩
  intro x xr nf R ε k far low kn per Y land graph
  have rp:0<R:=(bp.trans_le (le_max_left _ _)).trans far
  have lk:=low.2.trans_le (min_le_right d κ)
  let W:=primaryQuadraticAngularHorn L
  let Q:Set ℂ:={z|4*L<z.re ∧ 0<z.im/k}
  let U:=primarySignedAngularDomain L k
  let p:C(ℝ,E3):=Y.comp ⟨Complex.ofReal,Complex.continuous_ofReal⟩
  obtain ⟨F,cf,ext⟩:=horn x xr nf ((le_max_left _ _).trans_lt far) ⟨low.1,low.2.trans_le (min_le_left _ _)⟩ p (by
    intro u up
    obtain ⟨pr,ps,lt,ub⟩:=graph (u:ℂ) up.le (by simp)
    exact ⟨land _,by change P (Y (u:ℂ))=(Real.exp u:ℂ)*(R:ℂ);simpa only [Complex.ofReal_exp] using pr,ps.trans lt,ub⟩)
  let path(z:ℂ)(t:unitInterval):ℂ:=⟨z.re,t.val*z.im⟩
  have pc(z:ℂ):Continuous (path z):=by
    rw [show path z=(fun t:unitInterval=>(z.re:ℂ)+((t.val*z.im:ℝ):ℂ)*I) by funext t;apply Complex.ext <;> simp [path]]
    fun_prop
  have same(z:ℂ)(zw:z∈W)(angle:0≤z.im/k):F z=Y z:=by
    let g:C(unitInterval,E3):=Y.comp ⟨path z,pc z⟩
    have g0:g 0=p z.re:=congrArg Y (Complex.ext rfl (zero_mul _))
    have eq:=(ext z zw).2.2.2 g g0 (by
      intro t
      have zr:0≤(path z t).re:=by change 0≤z.re;have a:=zw.1;linarith
      have zi:0≤(path z t).im/k:=by change 0≤t.val*z.im/k;rw [mul_div_assoc];exact mul_nonneg t.property.1 angle
      exact ⟨land _,(graph _ zr zi).1⟩)
    exact eq.symm.trans (congrArg Y (Complex.ext rfl (one_mul _)))
  let E(z:ℂ):=if z∈W then F z else Y z
  have hornE(z:ℂ)(hz:z∈W):E z=F z:=ite_eq_left hz
  have origE(z:ℂ)(hz:0≤z.im/k):E z=Y z:=by by_cases m:z∈W;exact (hornE z m).trans (same z m hz);exact ite_eq_right m
  have ce:ContinuousOn E U:=(cf.congr hornE).union_of_isOpen (Y.continuous.continuousOn.congr (fun z (hz:z∈Q)=>origE z hz.2.le)) (primaryQuadraticAngularHorn_open L) ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const (continuous_im.div_const k)))
  have field(z:ℂ)(zu:z∈U):E z∈D.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ h (E z)∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8)):=by
    rcases zu with zw|zq
    · rw [hornE z zw];exact ⟨(ext z zw).1,(ext z zw).2.1,(ext z zw).2.2.1⟩
    · have zr:0≤z.re:=by have r:=zq.1;linarith
      rw [origE z zq.2.le]
      obtain ⟨pr,ps,lt,ub⟩:=graph z zr zq.2.le
      exact ⟨land _,pr,ps.trans lt,ub.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg low.1.le rp.le))⟩
  refine ⟨E,ce,?_⟩
  intro z zu
  refine ⟨(field z zu).1,(field z zu).2.1,(field z zu).2.2,origE z,?_⟩
  have ins(t:unitInterval):path z t∈U:=primarySignedAngularDomain_contract (zero_lt_one.trans_le lp) zu t
  let F₀:C(unitInterval,E3):=⟨fun t=>E (path z t),ce.comp_continuous (pc z) ins⟩
  let F₁:C(unitInterval,E3):=⟨fun t=>E (path z t+k • I),ce.comp_continuous ((pc z).add continuous_const) (fun t=>primarySignedAngularDomain_turn kn (ins t))⟩
  have zr:0≤z.re:=by have r:=primarySignedAngularDomain_real zu;linarith
  have z0:0≤(path z 0).im/k:=by simp [path]
  have z1:0≤(path z 0+k • I).im/k:=by simp [path,kn]
  have lo:h (F₁ 0)<h (F₀ 0):=by
    change h (E (path z 0+k • I))<h (E (path z 0))
    rw [origE _ z1,origE _ z0]
    exact (graph (path z 0) zr z0).2.2.1
  have strictly:=ord x xr nf F₁ F₀ (by
    intro t
    obtain ⟨m₁,p₁,h₁⟩:=field _ (primarySignedAngularDomain_turn kn (ins t))
    obtain ⟨m₀,p₀,_⟩:=field _ (ins t)
    have re:(path z t+k • I).re=z.re:=by simp [path]
    have proj:P (F₁ t)=P (F₀ t):=by rw [show P (F₁ t)=_ from p₁,show P (F₀ t)=_ from p₀,Complex.exp_add,Complex.real_smul,per,mul_one]
    have wide:R*Real.exp z.re≤‖F₁ t‖:=by
      apply le_trans _ ((concentrationPlaneProjection_properties flat.1).2.2.1 _)
      rw [show P (F₁ t)=_ from p₁,norm_mul,Complex.norm_exp,re,Complex.norm_real,Real.norm_of_nonneg rp.le,mul_comm]
    refine ⟨m₁,m₀,proj,((le_max_right _ _).trans_lt far).trans_le ((le_mul_of_one_le_right rp.le (Real.one_le_exp zr)).trans wide),?_⟩
    change |h (E (path z t+k • I))|<κ*‖F₁ t‖
    rw [abs_of_pos h₁.1]
    apply lt_of_le_of_lt h₁.2
    rw [re]
    calc
      ε*R*Real.exp (5*z.re/8) ≤ ε*(R*Real.exp z.re):=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg low.1.le rp.le)
      _ < κ*(R*Real.exp z.re):=mul_lt_mul_of_pos_right lk (mul_pos rp (Real.exp_pos _))
      _ ≤ _:=mul_le_mul_of_nonneg_left wide κp.le) 0 1 lo
  change h (E (path z 1+k • I))<h (E (path z 1)) at strictly
  rwa [show path z 1=z from Complex.ext rfl (one_mul _)] at strictly
end

section
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_given_low_actual_physical_full_turn_on_a_nonflat_primary_leaf_extends_to_all_exterior_radii_with_square_root_height_control_and_preserves_its_whole_marked_initial_arc
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∃C>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
      ∀{R k:ℝ},B<R → |k|=2*Real.pi → ∀γ:C(unitInterval,E3),
      (∀t,γ t∈D.leaf x ∧ P (γ t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ)) →
      ¬D.flatPlane n (h (γ 0)) → h (γ 0)∈Ioo (0:ℝ) (d*R) →
      ∃G:C(Ici (0:ℝ)×unitInterval,E3),(∀t,G (⟨0,show 0≤(0:ℝ) from le_rfl⟩,t)=γ t) ∧
        ∀u t,G (u,t)∈D.leaf x ∧ P (G (u,t))=Complex.exp ((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)*(R:ℂ) ∧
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
  have reg:=D.leaf_subset_regular xr (arc 0).1
  have eq:D.leaf (γ 0)=D.leaf x:=(D.leaf_eq_or_disjoint _ _).resolve_right fun e=>Set.disjoint_left.mp e (D.mem_leaf_self _) (arc 0).1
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
  have field(u:U)(t:unitInterval):G (u,t)∈D.leaf x ∧ P (G (u,t))=Complex.exp ((u.val:ℂ)+((k*t.val:ℝ):ℂ)*I)*(R:ℂ) ∧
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
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∃C>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
    ∀{R k:ℝ},B<R → |k|=2*Real.pi → ∀γ:ℕ→C(unitInterval,E3),
     (∀i t,γ i t∈D.leaf x ∧ P (γ i t)=Complex.exp (((k*t.val:ℝ):ℂ)*I)*(R:ℂ)) →
     (∀i,γ i 1=γ (i+1) 0 ∧ h (γ (i+1) 0)<h (γ i 0)) →
     (∀i,¬D.flatPlane n (h (γ i 0)) ∧ h (γ i 0)∈Ioo (0:ℝ) (d*R)) →
     ∃G:ℕ→C(Ici (0:ℝ)×unitInterval,E3),(∀i t,G i (⟨0,show 0≤(0:ℝ) from le_rfl⟩,t)=γ i t) ∧
      (∀i u,G i (u,1)=G (i+1) (u,0)) ∧ ∀i u t,G i (u,t)∈D.leaf x ∧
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

end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_sufficiently_shallow_nonflat_primary_seed_starts_one_joint_actual_leaf_section_on_the_entire_infinite_exterior_logarithmic_strip_of_any_prescribed_finite_angular_width_with_square_root_height_growth
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.any_prescribed_genuine_descending_exterior_log_spiral_continues_to_the_union_of_its_full_descending_quadrant_and_a_two_sided_quadratic_horn_with_strict_full_turn_separation
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_given_low_actual_physical_full_turn_on_a_nonflat_primary_leaf_extends_to_all_exterior_radii_with_square_root_height_control_and_preserves_its_whole_marked_initial_arc
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.any_prescribed_sufficiently_low_descending_sequence_of_genuine_full_angular_turns_extends_as_a_coherent_strictly_ordered_family_of_marked_exterior_strips
