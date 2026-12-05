import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralLogarithmicContinuations
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem on_every_connected_parameter_set_two_true_nonflat_primary_lifts_with_identical_plane_projection_preserve_the_strict_height_order_of_any_mark_in_a_single_exterior_transverse_cone
    {T:Type*}[TopologicalSpace T][PreconnectedSpace T]{s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) → ∀f g:C(T,E3),
    (∀t,f t∈D.atlas.leaf x ∧ g t∈D.atlas.leaf x ∧ P (f t)=P (g t) ∧ B<‖f t‖ ∧ |h (f t)|<d*‖f t‖) →
    ∀t u:T,h (f t)<h (g t) → h (f u)<h (g u):=by
  intro P h
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|inner ℝ v n|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs])
  obtain ⟨B,bp,d,dp,uni⟩:=two_connected_continuous_spatial_lifts_on_one_nonflat_actual_primary_leaf_with_the_same_projection_and_one_common_mark_agree_if_one_lies_in_the_fixed_shallow_exterior_cone (T:=T) D flat normal P split
  refine ⟨B,bp,d,dp,?_⟩
  intro x xr nf f g all t u lt
  have hf:Continuous (fun v=>h (f v)):=f.continuous.inner continuous_const
  have hg:Continuous (fun v=>h (g v)):=g.continuous.inner continuous_const
  by_contra! ge
  obtain ⟨v,eq⟩:=intermediate_value_univ₂ hf hg lt.le ge
  have same:f v=g v:=by calc
    f v=concentrationPlaneInclusion flat.1 (P (f v))+h (f v) • n:=(dec _).symm
    _ = _:=by rw [(all v).2.2.1,eq];exact dec _
  exact lt.ne (congrArg h (uni x xr nf f g (fun v=>(all v).1) (fun v=>(all v).2.1) (fun v=>(all v).2.2.2) (fun v=>(all v).2.2.1) v same t))
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem any_prescribed_genuine_descending_exterior_log_spiral_continues_to_the_union_of_its_full_descending_quadrant_and_a_two_sided_quadratic_horn_with_strict_full_turn_separation
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃L≥(1:ℝ),∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
    ∀{R ε k:ℝ},B<R → ε∈Ioo (0:ℝ) d → k≠0 → Complex.exp ((k:ℂ)*I)=1 → ∀Y:C(ℂ,E3),
    (∀z,Y z∈D.atlas.leaf x) → (∀z:ℂ,0≤z.re → 0≤z.im/k →
      P (Y z)=Complex.exp z*(R:ℂ) ∧ 0<h (Y (z+k • I)) ∧ h (Y (z+k • I))<h (Y z) ∧ h (Y z)≤ε*R*Real.exp (z.re/2)) →
    ∃E:ℂ→E3,ContinuousOn E (primarySignedAngularDomain L k) ∧
      ∀z∈primarySignedAngularDomain L k,E z∈D.atlas.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧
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
  have field(z:ℂ)(zu:z∈U):E z∈D.atlas.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ h (E z)∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8)):=by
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
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem the_prescribed_global_physical_conjugate_on_any_true_low_exterior_spiral_differs_by_a_vanishing_term_on_all_bounded_displacements_of_its_descending_turn_marks
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (H x) →
    ∀(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ),Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)) →
    range (fun w:complexUnitDisk=>Z (w:ℂ))=D.atlas.leaf x →
    (∀w∈complexUnitDisk,HarmonicAt Z w ∧ (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w)) →
    AnalyticOnNhd ℂ F complexUnitDisk → (∀w∈complexUnitDisk,(F w).re=H (Z w) ∧ (F w).im=φ (Z w)) →
    ContinuousOn φ (D.atlas.leaf x) → ∀{R δ k C:ℝ},B<R → 0<δ → δ≤d → k≠0 → 0≤C →
    ∀Y:C(ℂ,E3),(∀z,Y z∈D.atlas.leaf x) →
      let m(i:ℕ):=H (Y ⟨0,k*(i:ℝ)⟩)
      Antitone m → (∀i,0≤ m i) → Tendsto m atTop (𝓝 0) →
      (∀z:ℂ,0<z.re → 0<z.im/k → P (Y z)=Complex.exp z*(R:ℂ) ∧ 0<H (Y z) ∧
        H (Y z)<δ*R*Real.exp (z.re/2) ∧ H (Y z)≤C*Real.exp (z.re/2)*m ⌊z.im/k⌋₊) →
      ∀{S:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤S ∧ t i∈Icc (0:ℝ) 1) →
      Tendsto (fun i:ℕ=>φ (Y ⟨u i,k*((i:ℝ)+t i)⟩)-φ (Y ⟨0,k*(i:ℝ)⟩)) atTop (𝓝 0):=by
  intro P H
  obtain ⟨B,bp,d,dp,K,kp,flux⟩:=a_prescribed_physical_harmonic_conjugate_on_the_global_disk_controls_every_true_shallow_quadrant_with_one_sheet_orientation_exact_flux_and_exponentially_integrable_errors D flat normal
  refine ⟨B,bp,d,dp,?_⟩
  intro x xr nf Z F φ emb ran geo an rep cφ R δ k C br δp dd kn cp Y land m anti pos null all S u t bounds
  obtain ⟨σ,sg,law⟩:=flux x xr nf Z F φ emb ran geo an rep br δp dd kn Y land (fun z zr zi=>⟨(all z zr zi).1,(all z zr zi).2.1,(all z zr zi).2.2.1⟩)
  apply bounded_radial_and_fractional_turn_displacements_have_vanishing_companion_oscillation_for_a_smooth_quadrant_with_seed_dependent_directional_gradient_control (φ ∘ Y) (cφ.comp_continuous Y.continuous land) m pos anti null kn (mul_nonneg kp.le cp) _ u t bounds
  intro z zr zi
  obtain ⟨_,sv,fx,fy,grad,_,_⟩:=law z zr zi
  let h:=H ∘ Y
  let v:=φ ∘ Y
  let W:=Real.sqrt (1+((fderiv ℝ h z 1)^2+(fderiv ℝ h z I)^2)/‖Complex.exp z*(R:ℂ)‖^2)
  have wp:1≤W:=Real.one_le_sqrt.mpr (le_add_of_nonneg_right (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
  refine ⟨sv.differentiableAt (by simp),?_⟩
  intro w
  have est:=the_full_directional_derivative_of_a_physical_conjugate_on_a_log_graph_is_the_rotated_height_differential_divided_by_its_area_factor (fderiv ℝ h z) (fderiv ℝ v z) wp sg fx fy grad w
  apply est.2.trans
  have b:=mul_le_mul_of_nonneg_left (all z zr zi).2.2.2 kp.le
  exact mul_le_mul_of_nonneg_right (b.trans_eq (by ring)) (norm_nonneg w)
end

section
set_option maxHeartbeats 950000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem every_finite_logarithmic_window_about_a_shallow_nonflat_exterior_seed_carries_its_same_physical_leaf_height_as_a_genuine_ordered_minimal_graph_on_the_whole_interior
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {K:Set ℂ}(compact:IsCompact K)(zero:(0:ℂ)∈K){M:ℝ}(mp:0≤M)(lower:∀z∈K,-M≤z.re):
    let P:=concentrationPlaneProjection flat.1
    ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
    inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
    let b:=Complex.log (P y)
    ∃Y:ℂ→E3,Y b=y ∧ ContinuousOn Y ((fun z=>z-b) ⁻¹' K) ∧
      (∀z:ℂ,z-b∈K → Y z∈D.atlas.leaf y ∧ P (Y z)=Complex.exp z ∧ 0< inner ℝ (Y z) n) ∧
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
  have positive:∀q∈D.atlas.leaf y,0< inner ℝ q n:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr hy.1.ne').resolve_right (fun bad=>hy.1.asymm (bad y (D.atlas.mem_leaf_self _)))
  let Y:ℂ→E3:=fun z=>if h:z-b∈K then F ⟨z-b,h⟩ else y
  have yk{z:ℂ}(hz:z-b∈K):Y z=F ⟨z-b,hz⟩:=dite_eq_left hz
  have inleaf(z:ℂ):Y z∈D.atlas.leaf y:=by
    by_cases hz:z-b∈K
    · rw [yk hz];exact (all _).1
    · rw [show Y z=y from dite_eq_right hz];exact D.atlas.mem_leaf_self _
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
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr nf
  let _:=D.atlas.intrinsicLeafTopology yr
  let Z:ℂ→IntrinsicBlowdownLeaf D.atlas y:=fun z=>⟨Y z,inleaf z⟩
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer yr (fun q hq=>D.regular q hq.2) D.hits N nc nu no single
  have cz:ContinuousOn Z U:=emb.isInducing.continuousOn_iff.mpr (cy.mono inc)
  have hi:A*inner ℝ y n<κ*(σ*‖P y‖):=by
    have q:=hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) yp.le)
    rw [show ((κ*σ)/A)*‖P y‖=κ*(σ*‖P y‖)/A by ring] at q
    simpa only [mul_comm A] using (lt_div_iff₀ ap).mp q
  have tilt(z:ℂ)(zu:z∈U):∀v∈D.atlas.tangentPlane (Y z),|inner ℝ (coordinateToEuclidean v) n|≤‖coordinateToEuclidean v‖/4:=by
    have zk:z-b∈K:=inc zu
    have scale:σ*‖P y‖≤‖Y z‖:=calc
      _ ≤ ‖Complex.exp (z-b)‖*‖P y‖:=mul_le_mul_of_nonneg_right (by rw [Complex.norm_exp];exact Real.exp_le_exp.mpr (lower _ zk)) yp.le
      _ = ‖P (Y z)‖:=by rw [yk zk,(all _).2.1,norm_mul]
      _ ≤ _ :=pn _
    have sz:S<σ*‖P y‖:=by simpa only [mul_comm σ] using (div_lt_iff₀ sp).mp ((le_max_right _ _).trans_lt far)
    apply quarter _ (D.atlas.leaf_subset_regular yr (inleaf _)) (sz.trans_le scale)
    rw [abs_of_pos (positive _ (inleaf z))]
    have floor:=((all (⟨z-b,zk⟩:K)).2.2.trans_lt hi).trans_le (mul_le_mul_of_nonneg_left scale κp.le)
    rw [yk zk] at *
    exact floor
  simpa only [sub_zero] using D.atlas.the_positive_height_of_a_continuous_actual_leaf_section_in_exponential_plane_coordinates_at_any_physical_center_forms_an_ordered_minimal_logarithmic_pair_with_zero yr flat.1 0 op Z cz (fun z hz=>by simpa only [sub_zero] using py (inc hz)) (fun z _=>by simpa only [sub_zero] using positive _ (inleaf z)) tilt
end

section
set_option maxHeartbeats 1100000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem the_actual_height_on_each_whole_finite_logarithmic_disk_of_a_shallow_nonflat_primary_leaf_is_bounded_by_one_universal_constant_times_exp_of_one_quarter_the_log_distance_from_its_seed
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {L:ℝ}(lp:0<L):
    let P:=concentrationPlaneProjection flat.1
    ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℂ→E3,G 0=y ∧ ContinuousOn G (closedBall 0 L) ∧
        ∀z∈closedBall (0:ℂ) L,G z∈D.atlas.leaf y ∧ P (G z)=Complex.exp z*P y ∧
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
open scoped Topology RealInnerProductSpace

theorem there_is_a_fixed_positive_radial_logarithmic_step_whose_actual_exterior_primary_patch_from_every_sufficiently_shallow_nonflat_seed_improves_relative_height_and_retains_any_prescribed_angular_margin
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    ∃L>0,∀V>0,∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℂ→E3,G 0=y ∧ ContinuousOn G (closedBall 0 (L+V)) ∧
        (∀z∈closedBall (0:ℂ) (L+V),G z∈D.atlas.leaf y ∧ P (G z)=Complex.exp z*P y ∧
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
set_option maxHeartbeats 1200000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem every_fixed_sufficiently_shallow_nonflat_primary_seed_carries_an_infinite_chain_of_genuine_same_leaf_logarithmic_patches_with_exact_radial_centers_and_square_root_height_growth
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    ∃L:ℝ,0<L ∧ ∀V:ℝ,0<V → ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℕ→ℂ→E3,G 0 0=y ∧ (∀j,G (j+1) 0=G j (L:ℂ)) ∧
        ∀j,ContinuousOn (G j) (closedBall 0 (L+V)) ∧
          ∀z∈closedBall (0:ℂ) (L+V),G j z∈D.atlas.leaf y ∧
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
  let S: Set E3:={q | q∈D.atlas.leaf y ∧ B<‖P q‖ ∧ h q∈Ioo (0:ℝ) (d*‖P q‖)}
  have root:y∈S:=⟨D.atlas.mem_leaf_self _,far,hy⟩
  have nfq(q:E3)(ql:q∈D.atlas.leaf y):¬IsFlatBlowdownPlane D.atlas n (h q):=by
    intro fq
    by_cases e:h y=h q
    · apply nf
      change IsFlatBlowdownPlane D.atlas n (h y)
      rwa [e]
    · rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside fq yr e with up|dn
      · exact (lt_irrefl (h q)) (up q ql)
      · exact (lt_irrefl (h q)) (dn q ql)
  have supply(q:S):∃F:ℂ→E3,F 0=q.val ∧ ContinuousOn F K ∧
      (∀z∈K,F z∈D.atlas.leaf y ∧ P (F z)=Complex.exp z*P q.val ∧ h (F z)∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*h q.val)) ∧
      h (F (L:ℂ)) ≤ Real.exp (L/2)*h q.val := by
    have eq:D.atlas.leaf q.val=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) q.property.1
    obtain ⟨F,center,cont,all,gain⟩:=chart q.val (D.atlas.leaf_subset_regular yr q.property.1) q.property.2.1 (nfq _ q.property.1) q.property.2.2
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
set_option maxHeartbeats 1500000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem at_all_exterior_radii_the_logarithmic_patches_of_one_fixed_sufficiently_shallow_primary_seed_match_on_their_whole_shared_angular_edges
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    ∃L:ℝ,0<L ∧ ∀V:ℝ,0<V → ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℕ→ℂ→E3,G 0 0=y ∧ (∀j,∀v∈Icc (-V) V,G j ((L:ℂ)+(v:ℂ)*I)=G (j+1) ((v:ℂ)*I)) ∧
        ∀j,ContinuousOn (G j) (closedBall 0 (L+V)) ∧
          ∀z∈closedBall (0:ℂ) (L+V),G j z∈D.atlas.leaf y ∧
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
  have leaf₁(i:J):f i∈D.atlas.leaf y:=((fields _).2 _ (bk i)).1
  have leaf₂(i:J):g i∈D.atlas.leaf y:=((fields _).2 _ (ck i)).1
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

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.at_all_exterior_radii_the_logarithmic_patches_of_one_fixed_sufficiently_shallow_primary_seed_match_on_their_whole_shared_angular_edges
