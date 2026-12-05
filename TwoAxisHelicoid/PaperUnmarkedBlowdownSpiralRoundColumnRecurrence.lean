import TwoAxisHelicoid.PaperEveryBasalPointOfRawCurvatureConcentrationIncludingTheOriginalCoreCapturesAllClopenCompactLimitPiecesMeetingASmallConcentricBall
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralPhysicalReturnOrbits
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
section
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem every_compact_region_of_any_nonflat_primary_leaf_which_approaches_a_basal_singularity_has_an_intrinsic_frontier_point_within_the_larger_physical_ball (s:PaperSurface) :
    ∃ε>0,∀{a:ℕ→ℝ}(D:RawEndLimit s a),
      ∀{w n:E3},w∈D.P → IsFlatBlowdownPlane D.atlas n 0 →
      ∀{r:ℝ},0<r → r≤captureRadius w →
      ∀{y:E3},∀yr:y∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      letI:=D.atlas.intrinsicLeafTopology yr
      ∀K:Set (IntrinsicBlowdownLeaf D.atlas y),IsCompact K →
      ∀p∈K,dist p.position w<ε*r → ∃z∈frontier K,dist z.position w≤r:=by
  classical
  obtain ⟨ε,ep,force⟩:=every_genuine_basal_singularity_including_the_origin_captures_each_compact_relatively_open_limit_piece_meeting_its_uniform_proportional_inner_ball s
  refine ⟨ε,ep,?_⟩
  intro a D w n ws flat r rp far y yr gap
  let _:=D.atlas.intrinsicLeafTopology yr
  intro K ck p pk near
  by_contra! outside
  have edge:∀z∈frontier K,¬ dist z.position w≤r:=fun z hz=>(outside z hz).not_ge
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr gap
  have cx:Continuous X:=D.atlas.intrinsicLeaf_position_continuous yr
  have loc:∀z∈(X '' K)∩closedBall w r,∀ᶠ v in 𝓝 z,v∈D.L → v∈X '' K:=by
    rintro z ⟨⟨q,qk,rfl⟩,close⟩
    have iq:q∈interior K:=by
      by_contra h
      exact edge q ⟨subset_closure qk,h⟩ (mem_closedBall.mp close)
    have qr:=D.atlas.leaf_subset_regular yr q.mem_leaf
    let P:=D.atlas.patches q.position qr
    let V:={b:ℂ|∃ k∈interior K,k.position=coordinateToEuclidean (P.position b)}
    have oi:IsOpen (interior K):=isOpen_interior
    have nb:V∈𝓝 (0:ℂ):=oi q iq
    filter_upwards [single_sheet_actual_patch_fills_nearby_support D.finer D.atlas qr (D.regular _ qr.2) D.hits N nc nu no (single _ q.mem_leaf) P nb] with v hv
    intro vl
    obtain ⟨b,⟨k,ik,eq⟩,rfl⟩:=hv vl
    exact ⟨k,interior_subset ik,eq⟩
  have pr:=D.atlas.leaf_subset_regular yr p.mem_leaf
  obtain ⟨q,_,eq⟩:=force D ws rp far (ck.image cx) loc pr.1 ⟨p,pk,rfl⟩ near
  change q.position=w at eq
  exact (D.atlas.leaf_subset_regular yr q.mem_leaf).2 (eq.symm ▸ ws)
end

section
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem every_actual_closed_round_projected_turn_on_any_positive_primary_gap_leaf_which_surrounds_a_basal_singularity_reaches_a_uniform_positive_height (s:PaperSurface) :
    ∃ε>0,∀{a:ℕ→ℝ}(D:RawEndLimit s a),
      ∀{w n:E3},w∈D.P → inner ℝ w n=0 → IsFlatBlowdownPlane D.atlas n 0 →
      ∀(P:E3→L[ℝ]ℂ),(∀v,‖P v‖≤‖v‖) → (∀v,‖v‖≤‖P v‖+|inner ℝ v n|) →
      ∀{r R:ℝ}{c:ℂ},0<r → r≤captureRadius w → r+‖P w-c‖<R →
      ∀{y:E3},y∈D.L\D.P → 0< inner ℝ y n → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      ∀γ:sphere (0:ℂ) 1→E3,Continuous γ → (∀t,γ t∈D.atlas.leaf y) →
      (∀t,P (γ t)=c+R • (t:ℂ)) → ∃t,ε*r≤ inner ℝ (γ t) n:=by
  classical
  obtain ⟨ε,ep,force⟩:=every_compact_region_of_any_nonflat_primary_leaf_which_approaches_a_basal_singularity_has_an_intrinsic_frontier_point_within_the_larger_physical_ball s
  refine ⟨ε/2,half_pos ep,?_⟩
  intro a D w n ws wh flat P pn split r R c rp far rad y yr pos gap γ gc gr circle
  by_contra! low
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  let _:=D.atlas.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,⟨plane⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr gap
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer yr (fun z hz=>D.regular z hz.2) D.hits N nc nu no single
  let γ':sphere (0:ℂ) 1→IntrinsicBlowdownLeaf D.atlas y:=fun t=>⟨γ t,gr t⟩
  have cg:Continuous γ':=emb.isInducing.continuous_iff.mpr gc
  have Rpos:0<R:=lt_trans (by linarith only [rp,norm_nonneg (P w-c)]) rad
  have ig:Injective γ':=by
    intro u v eq
    apply Subtype.ext
    apply (smul_right_injective ℂ Rpos.ne')
    exact add_left_cancel ((circle u).symm.trans ((congrArg (fun z:IntrinsicBlowdownLeaf D.atlas y=>P z.position) eq).trans (circle v)))
  have eg:IsEmbedding (plane.symm ∘ γ'):=(plane.symm.continuous.comp cg).isClosedEmbedding (plane.symm.injective.comp ig) |>.isEmbedding
  obtain ⟨T,par⟩:=planar_schoenflies_between_parametrizations Subtype.val (plane.symm ∘ γ') IsEmbedding.subtypeVal eg
  let F:=T.trans plane
  have boundary(t:sphere (0:ℂ) 1):F (t:ℂ)=γ' t:=by
    change plane (T ((t:ℂ)))=γ' t
    rw [par];exact plane.apply_symm_apply _
  let K:=F '' closedBall (0:ℂ) 1
  have ck:IsCompact K:=(isCompact_closedBall _ _).image F.continuous
  have onRim(q:IntrinsicBlowdownLeaf D.atlas y)(hq:q∈frontier K):∃t:sphere (0:ℂ) 1,q=γ' t:=by
    have qk:q∈K:=ck.isClosed.closure_eq ▸ hq.1
    obtain ⟨z,hz,rfl⟩:=qk
    have no:z∉ball (0:ℂ) 1:=by
      intro zi
      apply hq.2
      exact (interior_maximal (image_mono ball_subset_closedBall) (F.isOpenMap _ isOpen_ball)) (mem_image_of_mem F zi)
    have norm:‖z‖=1:=(mem_closedBall_zero_iff.mp hz).antisymm (le_of_not_gt (fun lt=>no (mem_ball_zero_iff.mpr lt)))
    exact ⟨⟨z,mem_sphere_zero_iff_norm.mpr norm⟩,boundary ⟨z,mem_sphere_zero_iff_norm.mpr norm⟩⟩
  have cx:Continuous X:=D.atlas.intrinsicLeaf_position_continuous yr
  have cov:=every_continuous_disk_with_the_prescribed_circular_boundary_hits_every_interior_point
    (f:=P ∘ X ∘ F) (P.continuous.comp (cx.comp F.continuous)).continuousOn (y:=P w) (c:=c) (r:=R) (by linarith only [rad,rp]) (by
      intro t
      change P (F (t:ℂ)).position=_
      rw [boundary];exact circle t)
  obtain ⟨z,zi,zproj⟩:=cov
  let t₀:sphere (0:ℂ) 1:=⟨1,by simp⟩
  let H:E3→L[ℝ]ℝ:=innerSL ℝ n
  have height(v:E3):H v=inner ℝ v n:=by change inner ℝ n v=inner ℝ v n;exact real_inner_comm v n 
  have zK:F z∈K:=mem_image_of_mem F (ball_subset_closedBall zi)
  have up:=each_linear_physical_height_on_a_true_regular_leaf_obeys_the_maximum_principle_on_every_anchored_compact_intrinsic_region D.atlas yr H ck
    (B:=ε/2*r) ⟨F (t₀:ℂ),mem_image_of_mem F (sphere_subset_closedBall t₀.property),by rw [height,boundary];exact (low t₀).le⟩
    (by intro q qf;obtain ⟨t,rfl⟩:=onRim q qf;rw [height];exact (low t).le) (F z) zK
  rw [height] at up
  have side:∀v∈D.atlas.leaf y,0< inner ℝ v n:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr pos.ne' with positive|negative
    · exact positive
    · exact (pos.not_gt (negative y (D.atlas.mem_leaf_self y))).elim
  have zd:dist (F z).position w<ε*r:=by
    have b:=split ((F z).position-w)
    change P (F z).position=P w at zproj
    rw [map_sub,zproj,sub_self,norm_zero,zero_add,inner_sub_left,wh,sub_zero,abs_of_pos (side _ (F z).mem_leaf)] at b
    rw [dist_eq_norm]
    linarith only [up,b,mul_pos ep rp]
  obtain ⟨q,qf,close⟩:=force D ws flat rp far yr gap K ck (F z) zK zd
  obtain ⟨t,rfl⟩:=onRim q qf
  have lim:dist (P (γ t)) (P w)≤r:=by
    rw [dist_eq_norm,←map_sub]
    exact (pn _).trans close
  have distR:dist (P (γ t)) c=R:=by
    rw [circle,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg Rpos.le,mem_sphere_zero_iff_norm.mp t.property,mul_one]
  have tri:=dist_triangle (P (γ t)) (P w) c
  rw [distR,dist_eq_norm (P w) c] at tri
  linarith only [lim,rad,tri]
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem two_ordered_genuine_shallow_primary_sections_in_exponential_projection_coordinates_form_a_small_slope_logarithmic_minimal_pair_on_their_whole_open_domain
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) → ∀{R:ℝ},0<R →
    ∀{U:Set ℂ},IsOpen U → ∀F G:ℂ→E3,ContinuousOn F U → ContinuousOn G U →
    (∀A∈({F,G}:Set (ℂ→E3)),∀z∈U,A z∈D.atlas.leaf x ∧ P (A z)=Complex.exp z*(R:ℂ) ∧
       B<‖P (A z)‖ ∧ h (A z)∈Ioo (0:ℝ) (d*‖P (A z)‖)) →
    (∀z∈U,h (F z)<h (G z)) →
    CMLogSeparationPair (fun z=>h (F z)/R) (fun z=>h (G z)/R) U ∧
    CMLogSeparationPair (fun _=>0) (fun z=>h (G z)/R) U:=by
  intro P h
  obtain ⟨B,bp,d,dp,K,kp,jet⟩:=every_actual_shallow_section_on_an_open_log_domain_has_analytic_normalized_height_with_zero_graph_mean_curvature_the_polynomial_minimal_equation_and_all_first_derivatives_controlled_by_height D flat normal
  let δ:=min d (1/(4*K))
  refine ⟨B,bp,δ,lt_min dp (by positivity),?_⟩
  intro x xr nf R rp U op F G cF cG all order
  have proj(q:E3):‖P q‖≤‖q‖:=(concentrationPlaneProjection_properties flat.1).2.2.1 q
  have data(A:ℂ→E3)(mem:A∈({F,G}:Set (ℂ→E3))):
      let u:=fun z=>h (A z)/R
      ∀z∈U,ContDiffAt ℝ 2 u z ∧ SublinearSepLogMinimal u z ∧
        (fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2≤Real.exp (2*z.re)/4:=by
    intro u
    have ca:ContinuousOn A U:=by rcases Set.mem_insert_iff.mp mem with rfl|e;exact cF;exact Set.mem_singleton_iff.mp e ▸ cG
    have field:=jet x xr nf rp op A ca (by
      intro z hz
      obtain ⟨m,p,b,s⟩:=all A mem z hz
      exact ⟨m,p,b.trans_le (proj _),s.1,s.2.trans_le (mul_le_mul (min_le_left _ _) (proj _) (norm_nonneg _) dp.le)⟩)
    intro z hz
    obtain ⟨an,mean,_,grad⟩:=field z hz
    have sm:ContDiffAt ℝ 2 u z:=an.contDiffAt
    refine ⟨sm,the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point sm mean,?_⟩
    obtain ⟨_,p,_,pos,ub⟩:=all A mem z hz
    have nr:‖P (A z)‖=Real.exp z.re*R:=by rw [p,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le]
    have ub':u z≤δ*Real.exp z.re:=by
      apply (div_le_iff₀ rp).mpr
      rw [nr] at ub
      exact ub.le.trans_eq (mul_assoc _ _ _).symm
    have kd:K*δ≤1/4:=by
      calc
        _≤K*(1/(4*K)):=mul_le_mul_of_nonneg_left (min_le_right _ _) kp.le
        _=_:=by field_simp
    have a:K*u z≤Real.exp z.re/4:=by
      calc
        _≤K*(δ*Real.exp z.re):=mul_le_mul_of_nonneg_left ub' kp.le
        _=(K*δ)*Real.exp z.re:=by ring
        _≤(1/4)*Real.exp z.re:=mul_le_mul_of_nonneg_right kd (Real.exp_pos _).le
        _=_:=by ring
    have sz(b:ℂ)(nb:‖b‖=1):(fderiv ℝ u z b)^2≤(Real.exp z.re/4)^2:=by
      have bound:|fderiv ℝ u z b|≤Real.exp z.re/4:=(by simpa only [nb,mul_one] using grad b : |fderiv ℝ u z b|≤K*u z) |>.trans a
      simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) (by positivity:0≤Real.exp z.re/4)).mpr bound)
    have aa:=sz 1 norm_one
    have bb:=sz I Complex.norm_I
    rw [show 2*z.re=z.re+z.re by ring,Real.exp_add]
    nlinarith [sq_nonneg (Real.exp z.re)]
  have f:=data F (by simp)
  have g:=data G (by simp)
  have gp(z:ℂ)(hz:z∈U):0<h (G z)/R:=div_pos (all _ (by simp) z hz).2.2.2.1 rp
  refine ⟨⟨op,fun z hz=>(f z hz).1,fun z hz=>(g z hz).1,fun z hz=>(f z hz).2.1,fun z hz=>(g z hz).2.1,fun z hz=>(f z hz).2.2,fun z hz=>(g z hz).2.2,fun z hz=>div_lt_div_of_pos_right (order z hz) rp⟩,?_⟩
  exact ⟨op,fun _ _=>contDiffAt_const,fun z hz=>(g z hz).1,fun z _=>by
    have fx:sublinearSepLogFluxX (fun _=>0)=(fun _=>0):=by funext q;simp [sublinearSepLogFluxX]
    have fy:sublinearSepLogFluxY (fun _=>0)=(fun _=>0):=by funext q;simp [sublinearSepLogFluxY]
    simp [SublinearSepLogMinimal,fx,fy],fun z hz=>(g z hz).2.1,fun z _=>by simp;positivity,fun z hz=>(g z hz).2.2,gp⟩
end

section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem every_positive_leaf_in_a_regular_central_gap_reaches_arbitrarily_low_points_of_each_exact_vertical_fiber_over_every_regular_point_of_its_whole_bottom_plane
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0){x:E3}(xr:x∈D.L\D.P)
    (pos:0 < inner ℝ x n)(gap:∀v∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n v):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    ∀z:E3,z∉D.P→H z=0→∀ε>0,∃v∈D.atlas.leaf x,P v=P z ∧ 0<H v ∧ H v<ε:=by
  intro P H
  have swap(v:E3):H v=inner ℝ v n:=real_inner_comm v n
  have above:∀v∈D.atlas.leaf x,0 < inner ℝ v n:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr pos.ne').resolve_right (fun bad=>pos.asymm (bad x (D.atlas.mem_leaf_self _)))
  have cl:closure (D.atlas.leaf x)⊆{z:E3|0≤ inner ℝ z n}:=closure_minimal (fun z hz=>(above z hz).le) (isClosed_le continuous_const (continuous_id.inner continuous_const))
  obtain ⟨c,low,fc,q,qr,qh,contact⟩:=every_regular_leaf_of_any_unmarked_original_blowdown_has_a_regular_spatial_contact_with_a_genuine_plane_at_most_as_far_from_the_core_as_its_starting_height s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr
  have cn:0≤c:=qh ▸ cl contact
  have cle:c≤ inner ℝ x n:=low.elim (fun e=>by rw [abs_of_nonneg cn,abs_of_pos pos] at e;exact e.le) (fun e=>e.le)
  have c0:c=0:=le_antisymm (le_of_not_gt (fun cp=>gap c ⟨cp,cle⟩ fc)) cn
  have count:=flat_plane_singular_countable paper_unconditional_one_sided_disk_estimate s a D.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside flat
  have plane:=D.atlas.one_sided_leaf_closure_contains_supporting_plane D.finer D.regular D.hits D.outside xr flat.1 (fun v hv=>(above v hv).le) (by rwa [inter_comm]) ⟨q,contact,qr.2,qh.trans c0⟩
  intro z regular height ε ep
  have hit:z∈closure (D.atlas.leaf x):=plane ⟨(swap z).symm.trans height,regular⟩
  obtain ⟨η,ρ,δ,ηp,ρp,δp,charts⟩:=D.near_each_regular_central_face_point_every_sufficiently_low_positive_primary_leaf_seed_extends_to_a_uniform_horizontal_graph_with_two_sided_multiplicative_height_control flat regular
  let d:=min η (min ρ (min δ (ε/2)))
  have dp:0<d:=lt_min ηp (lt_min ρp (lt_min δp (half_pos ep)))
  obtain ⟨v,vin,vd⟩:=Metric.mem_closure_iff.mp hit d dp
  have near:dist v z<d:=by simpa only [dist_comm] using vd
  have vp:0<H v:=by rw [swap];exact above v vin
  have small:H v<d:=by
    have ih:=abs_real_inner_le_norm n (v-z)
    rw [inner_sub_right,flat.1,one_mul,←dist_eq_norm,show inner ℝ n z=0 from height,sub_zero,abs_of_pos vp] at ih
    exact ih.trans_lt near
  have dρ:d≤ρ:=(min_le_right _ _).trans (min_le_left _ _)
  have dδ:d≤δ:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have dε:d≤ε/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have close:P z∈ball (P v) ρ:=by
    apply mem_ball.mpr
    rw [dist_eq_norm,←map_sub]
    have lim:‖P (z-v)‖≤‖z-v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1 _
    exact lim.trans_lt ((show ‖z-v‖<d by rw [←dist_eq_norm,dist_comm];exact near).trans_le dρ)
  obtain ⟨G,_,law⟩:=charts v (D.atlas.leaf_subset_regular xr vin) (near.trans_le (min_le_left _ _)) vp (small.trans_le dδ)
  let t:ball (P v) ρ:=⟨P z,close⟩
  obtain ⟨inside,proj,_,hi⟩:=law t
  have same:D.atlas.leaf v=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint v x).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) vin
  have belongs:G t∈D.atlas.leaf x:=same ▸ inside
  exact ⟨G t,belongs,proj,by rw [swap];exact above _ belongs,by linarith only [hi,small,dε]⟩
end

section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem every_regular_round_face_circuit_surrounding_a_genuine_basal_singularity_has_infinitely_many_coherent_whole_turns_on_each_fixed_positive_gap_leaf_converging_uniformly_to_its_exact_physical_circle
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(ws:w∈D.P)(wh:inner ℝ w n=0)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀h∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n h):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    ∃C>0,∃d>0,(∀η>0,∃p∈D.atlas.leaf x,P p=P (σ 1) ∧ H p∈Ioo (0:ℝ) (min η d)) ∧
      ∀p∈D.atlas.leaf x,P p=P (σ 1)→H p<d→
       ∃z:ℕ→E3,∃γ:ℕ→C(unitInterval,E3),z 0=p ∧ (∀k,z k∈D.atlas.leaf x ∧ P (z k)=P (σ 1)) ∧
         StrictAnti (H ∘ z) ∧ Tendsto (H ∘ z) atTop (𝓝 0) ∧
         (∀k t,γ k t∈D.atlas.leaf x ∧ P (γ k t)=c+R • (τ t:ℂ) ∧ 0<H (γ k t) ∧ H (γ k t)≤C*H (z k)) ∧
         ((∀k,γ k 0=z k ∧ γ k 1=z (k+1)) ∨ (∀k,γ k 1=z k ∧ γ k 0=z (k+1))) ∧
         ∀η>0,∀ᶠ k in atTop,∀t:unitInterval,dist (γ k t) (σ (τ t))<η:=by
  intro P H τ R c enclosed σ regular level circ
  let e:=orientationCircleHomeomorph
  have τc:Continuous τ:=e.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)
  have τ0:τ 0=1:=by simp [τ,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
  have τ1:τ 1=1:=(congrArg e (show ((1:ℝ):OrientationCircle)=0 by simp)).trans τ0
  let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp τc⟩
  have β0:β 0=σ 1:=congrArg σ τ0
  have β1:β 1=β 0:=(congrArg σ τ1).trans β0.symm
  obtain ⟨ε,ep,pin⟩:=every_actual_closed_round_projected_turn_on_any_positive_primary_gap_leaf_which_surrounds_a_basal_singularity_reaches_a_uniform_positive_height s
  let r:=min (captureRadius w) ((R-‖P w-c‖)/2)
  have posr:0<r:=lt_min (captureRadius_pos w) (half_pos (sub_pos.mpr enclosed))
  have fits:r+‖P w-c‖<R:=by linarith only [show r≤(R-‖P w-c‖)/2 from min_le_right _ _,enclosed]
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|:=by
    intro v
    simpa only [map_zero,dist_zero_right,inner_zero_right,sub_zero,real_inner_comm v n] using the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 v 0
  have noTurn(g:C(unitInterval,E3))(tr:∀t,g t∈D.atlas.leaf x ∧ P (g t)=P (β t) ∧ H (g t)<ε*r):g 0≠g 1:=by
    intro equality
    let path:Path (g 0) (g 0):=⟨g,rfl,equality.symm⟩
    obtain ⟨f,factor,_⟩:=loop_as_orientation_circle path
    let G:C(Circle,E3):=f.comp e.symm
    have val(t:unitInterval):G (τ t)=g t:=by
      change f (e.symm (e (t.val:OrientationCircle)))=path t
      rw [e.symm_apply_apply];exact factor t
    have onto(u:Circle):∃t:unitInterval,τ t=u:=by
      let v:=AddCircle.equivIco (1:ℝ) 0 (e.symm u)
      let t:unitInterval:=⟨v.val,v.property.1,by simpa only [zero_add] using v.property.2.le⟩
      have eq:((t.val:ℝ):OrientationCircle)=e.symm u:=by change ((v.val:ℝ):OrientationCircle)=e.symm u;exact AddCircle.coe_equivIco
      exact ⟨t,by change e (t.val:OrientationCircle)=u;rw [eq,e.apply_symm_apply]⟩
    have land(u:Circle):G u∈D.atlas.leaf x:=by obtain ⟨t,rfl⟩:=onto u;rw [val];exact (tr t).1
    have pr(u:Circle):P (G u)=c+R • (u:ℂ):=by obtain ⟨t,rfl⟩:=onto u;rw [val];exact (tr t).2.1.trans (circ _)
    obtain ⟨u,uh⟩:=pin D ws wh flat P pn split posr (min_le_left _ _) fits xr xp (gap _ ⟨xp,le_rfl⟩) G G.continuous land pr
    obtain ⟨t,ut⟩:=onto u
    rw [←ut,val,real_inner_comm] at uh
    exact (tr t).2.2.not_ge uh
  obtain ⟨C,cp,d,dp,sequence⟩:=D.every_sufficiently_low_exact_point_of_a_fixed_positive_gap_leaf_above_a_regular_face_loop_with_no_low_closed_lift_begins_an_infinite_oriented_spiral_of_whole_turns_uniformly_descending_to_zero flat β β1 (fun t=>regular _) (fun t=>level _) xr xp gap ⟨ε*r,mul_pos ep posr,noTurn⟩
  refine ⟨C,cp,d,dp,?_,?_⟩
  · intro η hp
    obtain ⟨p,pl,pr,pos,small⟩:=D.every_positive_leaf_in_a_regular_central_gap_reaches_arbitrarily_low_points_of_each_exact_vertical_fiber_over_every_regular_point_of_its_whole_bottom_plane flat xr xp gap (σ 1) (regular 1) (level 1) (min η d) (lt_min hp dp)
    exact ⟨p,pl,pr,pos,small⟩
  · intro p pl pr low
    obtain ⟨z,g,z0,marks,dec,lim,tracks,ends⟩:=sequence p pl (pr.trans (congrArg P β0.symm)) low
    refine ⟨z,g,z0,fun k=>⟨(marks k).1,(marks k).2.trans (congrArg P β0)⟩,dec,lim,fun k t=>⟨(tracks k t).1,(tracks k t).2.1.trans (circ _),(tracks k t).2.2⟩,ends,?_⟩
    intro η positive
    have converge:Tendsto (fun k=>C*H (z k)) atTop (𝓝 0):=by simpa only [mul_zero,Function.comp_apply] using (tendsto_const_nhds (x:=C)).mul lim
    filter_upwards [converge.eventually_lt_const positive] with k width t
    obtain ⟨_,projection,height,bound⟩:=tracks k t
    have metric:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 (g k t) (σ (τ t))
    change _≤dist (P (g k t)) (P (β t))+|H (g k t)-H (σ (τ t))| at metric
    rw [projection,dist_self,zero_add,level,sub_zero,abs_of_pos height] at metric
    exact metric.trans_lt (bound.trans_lt width)
end

section
open Set Filter Function Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology

theorem the_turns_of_a_fixed_positive_primary_gap_leaf_about_any_basal_singularity_force_one_handedness_on_the_whole_lower_support_and_preserve_one_exact_positive_finite_full_fiber_rank_at_all_depths
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a)
    {n w:E3}(flat:IsFlatBlowdownPlane D.atlas n 0)(ws:w∈D.P)(wh:inner ℝ w n=0)
    {x:E3}(xr:x∈D.L\D.P)(xp:0 < inner ℝ x n)(gap:∀h∈Ioc (0:ℝ) (inner ℝ x n),¬IsFlatBlowdownPlane D.atlas n h):
    let P:=concentrationPlaneProjection flat.1
    let H:=fun z:E3=>inner ℝ n z
    let τ(t:unitInterval):Circle:=orientationCircleHomeomorph (t.val:OrientationCircle)
    ∀{R:ℝ}{c:ℂ},‖P w-c‖<R→∀σ:C(Circle,E3),(∀u,σ u∉D.P)→(∀u,H (σ u)=0)→(∀u,P (σ u)=c+R • (u:ℂ))→
    let β:C(unitInterval,E3):=⟨fun t=>σ (τ t),σ.continuous.comp (orientationCircleHomeomorph.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val))⟩
    let S:={q:E3|q∈D.L ∧ P q=P (σ 1) ∧ 0<H q}
    ∃η>0,∀δ>0,∃z:ℕ→E3,H (z 0)<δ ∧ (∀k,z k∈D.atlas.leaf x ∧ z k∈S) ∧ StrictAnti (H ∘ z) ∧ Tendsto (H ∘ z) atTop (𝓝 0) ∧
      ∃E:E3→E3→Prop,(E=D.positiveFacePathReturn flat β η ∨ E=Function.swap (D.positiveFacePathReturn flat β η)) ∧ (∀k,E (z k) (z (k+1))) ∧
       (∀p∈S,H p≤H (z 0)→(∃q∈S,E p q) ∧ ∀q,E p q→H q<H p) ∧
       let B:=fun i:ℕ=>{q:E3|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
       ∃N:ℕ,0<N ∧ (∀i,(B i).Finite ∧ Nat.card (B i)=N) ∧
        (∀i,∃F:B i ≃ B (i+1),(∀q,E q.val (F q).val) ∧ ∀q v:B i,H q.val<H v.val ↔ H (F q).val<H (F v).val) ∧
        ∀p∈S,H p<H (z 0)→∃!i:ℕ,p∈B i:=by
  classical
  intro P H τ R c inside σ regular level circle β S
  have τ0:τ 0=1:=by simp [τ,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
  have τ1:τ 1=1:=(congrArg orientationCircleHomeomorph (show ((1:ℝ):OrientationCircle)=0 by simp)).trans τ0
  have β0:β 0=σ 1:=congrArg σ τ0
  have lp:β 1=β 0:=(congrArg σ τ1).trans β0.symm
  obtain ⟨η,ep,d,dp,_,_,both,strict,count⟩:=D.every_regular_closed_central_face_path_transports_the_entire_ordered_low_positive_support_fiber_by_genuine_bidirectional_leaf_turns flat β lp (fun t=>regular _) (fun t=>level _) xp gap
  let T:=D.positiveFacePathReturn flat β η
  let S':={q:E3|q∈D.L ∧ P q=P (β 0) ∧ 0<H q}
  have ss:S'=S:=by dsimp only [S',S];rw [β0]
  have sep:InjOn H S:=by
    intro v vs q qs eq
    have pr:P v=P q:=vs.2.1.trans qs.2.1.symm
    have line:=the_distance_between_two_spatial_samples_is_at_most_their_orthogonal_projected_chord_plus_their_absolute_height_difference flat.1 v q
    change dist v q≤dist (P v) (P q)+|H v-H q| at line
    exact dist_le_zero.mp (by simpa only [pr,eq,dist_self,sub_self,abs_zero,add_zero] using line)
  obtain ⟨C,cp,g,gp,seeds,turns⟩:=D.every_regular_round_face_circuit_surrounding_a_genuine_basal_singularity_has_infinitely_many_coherent_whole_turns_on_each_fixed_positive_gap_leaf_converging_uniformly_to_its_exact_physical_circle flat ws wh xr xp gap inside σ regular level circle
  refine ⟨η,ep,?_⟩
  intro δ δp
  let a:=min δ (min d (η/C))
  have ap:0<a:=lt_min δp (lt_min dp (div_pos ep cp))
  obtain ⟨p,pl,proj,pos,low⟩:=seeds a ap
  have pa:H p<a:=low.trans_le (min_le_left _ _)
  have pd:H p<d:=pa.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have pη:C*H p<η:=by simpa only [mul_comm] using (lt_div_iff₀ cp).mp (pa.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨z,γ,start,marks,dec,lim,tracks,ends,_⟩:=turns p pl proj (low.trans_le (min_le_right _ _))
  have top(k:ℕ):H (z k)≤H p:=start ▸ dec.antitone (Nat.zero_le k)
  have positive(v:E3)(mem:v∈D.atlas.leaf x):0<H v:=by
    have all:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat xr xp.ne').resolve_right (fun bad=>xp.asymm (bad x (D.atlas.mem_leaf_self _)))
    change 0 < inner ℝ n v;rw [real_inner_comm];exact all _ mem
  have zs(k:ℕ):z k∈S:=⟨(D.atlas.leaf_subset_regular xr (marks k).1).1,(marks k).2,positive _ (marks k).1⟩
  have turn(k:ℕ):T (γ k 0) (γ k 1):=by
    have own:D.atlas.leaf (γ k 0)=D.atlas.leaf x:=(D.atlas.leaf_eq_or_disjoint _ _).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) (tracks k 0).1
    refine ⟨γ k,rfl,rfl,?_⟩
    intro t
    obtain ⟨member,pr,height,bound⟩:=tracks k t
    exact ⟨D.atlas.leaf_subset_regular xr member,own.symm ▸ member,pr.trans (circle (τ t)).symm,height,bound.trans_lt ((mul_le_mul_of_nonneg_left (top k) cp.le).trans_lt pη)⟩
  have full(v:E3)(vs:v∈S)(hv:H v≤H (z 0)):(∃q∈S,T v q) ∧ (∃q∈S,T q v):=by
    have vs':v∈S':=ss.symm ▸ vs
    obtain ⟨⟨u,us,ue⟩,q,qs,qe⟩:=both v vs' (hv.trans_lt (start ▸ pd))
    exact ⟨⟨u,ss ▸ us,ue⟩,q,ss ▸ qs,qe⟩
  have oriented:∃E:E3→E3→Prop,(E=T ∨ E=Function.swap T) ∧ (∀k,E (z k) (z (k+1))) ∧
      (∀v∈S,H v≤H (z 0)→(∃q∈S,E v q) ∧ (∃q∈S,E q v)) ∧
      (∀{u v u' v'},E u v→E u' v'→(H u<H u' ↔ H v<H v')):=by
    rcases ends with fwd|back
    · exact ⟨T,Or.inl rfl,fun k=>(fwd k).1 ▸ (fwd k).2 ▸ turn k,full,fun e f=>strict e f⟩
    · exact ⟨Function.swap T,Or.inr rfl,fun k=>(back k).2 ▸ (back k).1 ▸ turn k,fun v vs hv=>(full v vs hv).symm,fun e f=>(strict e f).symm⟩
  obtain ⟨E,which,edges,allSteps,order⟩:=oriented
  let B(i:ℕ):={q:E3|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
  obtain ⟨desc,covers,partition⟩:=a_cofinal_descending_orbit_of_an_ordered_return_forces_every_lower_seed_to_descend_and_transports_each_whole_semiopen_fiber_band_bijectively_to_the_next H S E z (fun v vs=>vs.2.2) sep dec lim edges (fun v vs hv=>(allSteps v vs hv).1) (fun v vs hv=>(allSteps v vs hv).2) (fun e f=>order e f)
  have finite(i:ℕ):(B i).Finite:=by
    by_contra fail
    have inst:Infinite (B i):=Set.infinite_coe_iff.mpr fail
    let f:=Infinite.natEmbedding (B i)
    obtain ⟨N,limit⟩:=count (H (z (i+1))) (zs (i+1)).2.2
    let u:=fun j:Fin (N+1)=>((f j.val).val:E3)
    have ui:Injective u:=Subtype.val_injective.comp (f.injective.comp Fin.val_injective)
    have impossible:=limit (N+1) u ui (fun j=>⟨by change u j∈S';rw [ss];exact (f j.val).property.1,(f j.val).property.2.1,(f j.val).property.2.2.le.trans ((top i).trans pd.le)⟩)
    omega
  have non(i:ℕ):(B i).Nonempty:=⟨z (i+1),zs _,le_rfl,dec (Nat.lt_succ_self i)⟩
  have card(i:ℕ):Nat.card (B i)=Nat.card (B 0):=by
    induction i with
    | zero=>rfl
    | succ i ih=>
      obtain ⟨F,_,_⟩:=covers i
      exact (Nat.card_congr F).symm.trans ih
  have first:0<Nat.card (B 0):=by
    let _:= (finite 0).fintype
    let _ : Nonempty (B 0):=(non 0).to_subtype
    exact Nat.card_pos
  refine ⟨z,start ▸ pa.trans_le (min_le_left _ _),fun k=>⟨(marks k).1,zs k⟩,dec,lim,E,which,edges,?_,Nat.card (B 0),first,fun i=>⟨finite i,card i⟩,covers,partition⟩
  exact fun v vs hv=>⟨(allSteps v vs hv).1,desc v vs hv⟩
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem on_every_genuine_shallow_primary_logarithmic_disk_one_universal_harnack_factor_controls_the_height_on_its_central_fifth_independently_of_its_radius
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
    ∀{L:ℝ},0<L → ∀F:C(closedBall (0:ℂ) L,E3),∀{c:ℂ},c≠0 →
    (∀t,F t∈D.atlas.leaf x ∧ P (F t)=Complex.exp t.val*c ∧ B<‖F t‖ ∧ h (F t)∈Ioo (0:ℝ) (d*‖F t‖)) →
    ∀t u:closedBall (0:ℂ) L,‖t.val‖≤L/5 → ‖u.val‖≤L/5 →
      h (F t)≤ minimalGraphSeparationHarnackConstant*h (F u):=by
  classical
  intro P h
  obtain ⟨B,bp,d,dp,quarter⟩:=in_one_fixed_exterior_cone_the_true_tangent_planes_of_every_regular_primary_point_make_at_most_quarter_tilt_with_the_actual_flat_level D flat
  refine ⟨B,bp,d,dp,?_⟩
  intro x xr nf L lp F c cn all
  let K:=closedBall (0:ℂ) L
  let b:=Complex.log c
  have eb:Complex.exp b=c:=Complex.exp_log cn
  let Y:ℂ→E3:=fun z=>if hz:z-b∈K then F ⟨z-b,hz⟩ else x
  have yk{z:ℂ}(hz:z-b∈K):Y z=F ⟨z-b,hz⟩:=dite_eq_left hz
  have inleaf(z:ℂ):Y z∈D.atlas.leaf x:=by
    by_cases hz:z-b∈K
    · rw [yk hz];exact (all _).1
    · rw [show Y z=x from dite_eq_right hz];exact D.atlas.mem_leaf_self _
  have cy:ContinuousOn Y ((fun z=>z-b) ⁻¹' K):=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (F.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) (fun z=>z.property))).congr (fun z=>(yk z.property).symm)
  let U:=ball b L
  have inc:U⊆(fun z=>z-b) ⁻¹' K:=fun z hz=>by
    change z-b∈closedBall 0 L
    simpa only [mem_closedBall,dist_zero_right,←dist_eq_norm] using (mem_ball.mp hz).le
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun p:s.carrier=>ν (coordinateToEuclidean (s.position p))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat xr nf
  let _:=D.atlas.intrinsicLeafTopology xr
  let Z:ℂ→IntrinsicBlowdownLeaf D.atlas x:=fun z=>⟨Y z,inleaf z⟩
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer xr (fun q hq=>D.regular q hq.2) D.hits N nc nu no single
  have cz:ContinuousOn Z U:=emb.isInducing.continuousOn_iff.mpr (cy.mono inc)
  have pair:CMLogSeparationPair (fun _=>0) (fun z=>h (Y z)) U:=by
    have build:=D.atlas.the_positive_height_of_a_continuous_actual_leaf_section_in_exponential_plane_coordinates_at_any_physical_center_forms_an_ordered_minimal_logarithmic_pair_with_zero xr flat.1 0 isOpen_ball Z cz
    simp only [sub_zero] at build
    apply build
    · intro z zu
      rw [show (Z z).position=Y z from rfl,yk (inc zu),(all _).2.1]
      change Complex.exp (z-b)*c=Complex.exp z
      rw [←eb,←Complex.exp_add,sub_add_cancel]
    · intro z zu
      change 0<h (Y z)
      rw [yk (inc zu)]
      exact (all (⟨z-b,inc zu⟩:K)).2.2.2.1
    · intro z zu v vt
      let t:K:=⟨z-b,inc zu⟩
      have yh:Y z=F t:=yk (inc zu)
      have tv:v∈D.atlas.tangentPlane (F t):=yh ▸ vt
      exact quarter _ (D.atlas.leaf_subset_regular xr (all t).1) (all t).2.2.1 (by rw [abs_of_pos (all t).2.2.2.1];exact (all t).2.2.2.2) v tv
  have halfSet:closedBall b (L/2)⊆U:=closedBall_subset_ball (half_lt_self lp)
  have central(t:K)(ht:‖t.val‖≤L/5):t.val+b∈ball b (L/2/2):=by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    linarith
  have eval(t:K):Y (t.val+b)=F t:=by
    rw [yk (show t.val+b-b∈K by rw [add_sub_cancel_right];exact t.property)]
    exact congrArg F (Subtype.ext (add_sub_cancel_right _ _))
  intro t u ht hu
  have cmp:=sector_harnack_log_ball pair.isOpen pair.lowSmooth pair.highSmooth pair.lowMinimal pair.highMinimal pair.lowSlope pair.highSlope (half_pos lp) halfSet (fun z hz=>pair.ordered z (halfSet (ball_subset_closedBall hz))) (central t ht) (central u hu)
  simpa only [sub_zero,eval] using cmp
end

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.on_every_genuine_shallow_primary_logarithmic_disk_one_universal_harnack_factor_controls_the_height_on_its_central_fifth_independently_of_its_radius
