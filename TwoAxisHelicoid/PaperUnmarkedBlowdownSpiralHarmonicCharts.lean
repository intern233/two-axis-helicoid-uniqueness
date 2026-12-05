import TwoAxisHelicoid.PaperAtEveryNonzeroBasalSingularityOfAnyFirstMergerNoPositivePrimaryLeafCanLieInAHeightGapWithoutAFlatLevelByTheActualPhysicalHorizontalConjugateAndSignedHerglotzEscape
import TwoAxisHelicoid.PaperRawEndLimit
noncomputable section
namespace TwoAxisHelicoid.Paper.RawEndLimit
section
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem at_any_nonzero_original_singularity_every_compact_portion_of_true_limit_support_relatively_open_in_a_closed_ball_that_reaches_its_smaller_ball_must_contain_the_singularity :
    ∃ε>0,∀{s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a),
      ∀{w:E3},w∈D.P → w≠0 → ∀{r:ℝ},0<r → r≤‖w‖/2 →
      ∀{K:Set E3},IsCompact K →
      (∀y∈K∩closedBall w r,∀ᶠ z in 𝓝 y,z∈D.L → z∈K) →
      ∀{x:E3},x∈D.L → x∈K → dist x w<ε*r → w∈K:=by
  obtain ⟨ε,ep,es,disks⟩:=raw_singular_samples_in_one_original_disk
  refine ⟨ε,ep,?_⟩
  intro s a D w singular nz r rp far K ck capture x xl xk dx
  by_contra absent
  obtain ⟨δ,dp,away⟩:=Metric.mem_nhds_iff.mp (ck.isClosed.isOpen_compl.mem_nhds absent)
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let W:=closedBall w r
  let C:=K∩W
  let E:=closure ((W∩D.L)\K)
  let O:=(closedBall w (δ/2))ᶜ
  have inO:C⊆O:=by
    intro z hz h
    exact away (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (half_lt_self dp))) hz.1
  have sep:Disjoint C E:=Set.disjoint_left.mpr (by
    intro y hy bad
    obtain ⟨z,hz,hz'⟩:=mem_closure_iff_nhds.mp bad _ (capture y hy)
    exact hz'.2 (hz hz'.1.2))
  have split:W∩D.L⊆C∪E:=by
    intro z hz
    by_cases zk:z∈K
    · exact Or.inl ⟨zk,hz.1⟩
    · exact Or.inr (subset_closure ⟨hz,zk⟩)
  obtain ⟨U,uo,cu,_,trap⟩:=captured_connected_pieces_in_compact_window
    (isCompact_closedBall w r) (ck.isClosed.inter isClosed_closedBall) isClosed_closure split sep isClosed_closedBall.isOpen_compl inO X D.outside
  have er:ε*r≤r:=by simpa using mul_le_mul_of_nonneg_right (show ε≤1 by linarith only [es]) rp.le
  have xu:x∈U:=cu ⟨xk,mem_closedBall.mpr (dx.le.trans er)⟩
  have got:=D.hits x xl (U∩ball w (ε*r)) ((uo.inter isOpen_ball).mem_nhds ⟨xu,dx⟩)
  let m:=min (δ/2) (ε*r)
  have mp:0 < m:=lt_min (half_pos dp) (mul_pos ep rp)
  obtain ⟨i,piece,trap',⟨q,qu,qn⟩,⟨b,bn,_⟩⟩:=((disks s D.atlas.positive D.shrinks w nz (D.singular w singular) r rp far).and
    (trap.and (got.and (D.singular w singular (ball w m) (ball_mem_nhds _ mp) 0)))).exists
  obtain ⟨t,ts,p,_,_,enters⟩:=piece
  let Z:=coordinateToEuclidean ∘ (fun q:s.carrier=>a i • s.position q)
  have eq:Z=X i:=funext (fun q=>map_smul _ _ _)
  let V:=connectedComponentIn (Z ⁻¹' ball w t) p
  have qv:q∈V:=enters q (by change Z q∈_;rw [eq];exact qn)
  have bv:b∈V:=enters b (by change Z b∈_;rw [eq];exact ball_subset_ball (min_le_right _ _) bn)
  have cz:Continuous Z:=coordinateToEuclidean.continuous.comp (s.closedEmbedding.continuous.const_smul (a i))
  have cap:=trap' (Z '' V) (isPreconnected_connectedComponentIn.image _ cz.continuousOn)
    (image_subset_iff.mpr ((connectedComponentIn_subset _ _).trans (preimage_mono ((ball_subset_ball ts.2.le).trans ball_subset_closedBall))))
    (by rw [eq];exact image_subset_range ..) ⟨Z q,⟨q,qv,rfl⟩,by rw [eq];exact qu⟩
  exact cap ⟨b,bv,rfl⟩ (by change Z b∈closedBall w (δ/2);rw [eq];exact ball_subset_closedBall (ball_subset_ball (min_le_left _ _) bn))
end

section
set_option maxHeartbeats 1000000
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃B>0,∃d>0,∃K>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (H x) →
      ∀Y:C(ℂ,E3),(∀z,Y z∈D.atlas.leaf x) → ∀(b:ℂ),b≠0 → ∀z:ℂ,B<‖Y z‖ →
      H (Y z)∈Ioo (0:ℝ) (d*‖Y z‖) → (∀ᶠ t in 𝓝 z,P (Y t)=Complex.exp t*b) →
      AnalyticAt ℝ (Y:ℂ→E3) z ∧ coordinateMeanCurvature (surfaceCartesianEquiv ∘ Y) z=0 ∧ Injective (fderiv ℝ (Y:ℂ→E3) z) ∧
      ∀v:ℂ,|fderiv ℝ (H ∘ Y) z v|≤K*H (Y z)*‖v‖ := by
  intro P H
  have pn:∀v,‖P v‖≤‖v‖:=(concentrationPlaneProjection_properties flat.1).2.2.1
  have act(v:E3):H v=inner ℝ v n:=real_inner_comm v n
  have dec:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map flat.1 (Or.inl (rfl:(1:ℝ)=1))).1
  have split(v:E3):‖v‖≤‖P v‖+|H v|:=by
    calc ‖v‖=‖concentrationPlaneInclusion flat.1 (P v)+inner ℝ v n • n‖:=congrArg norm (dec v).symm
         _≤_ := (norm_add_le _ _).trans_eq (by rw [(concentrationPlaneProjection_properties flat.1).2.2.2,norm_smul,flat.1,mul_one,Real.norm_eq_abs,act])
  obtain ⟨m,B,η,K,fm,bp,ep,kp,tilt⟩:=the_tangent_tilt_of_every_far_equatorial_leaf_of_an_arbitrary_original_blowdown_is_controlled_by_its_relative_distance_from_every_parallel_flat_level s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.shrinks D.finer D.atlas D.singular D.regular D.hits D.outside fm flat
  have eq(v:E3):|inner ℝ v m|=|H v|:=by
    rw [act]
    rcases parallel with rfl|ng
    · rfl
    · rw [ng,inner_neg_right,abs_neg]
  refine ⟨B,bp,min η ((1/4)/K),lt_min ep (div_pos (by norm_num) kp),2*K,mul_pos (by norm_num) kp,?_⟩
  intro x xr nf Y member b bn z far hy proj
  have xp:=bp.trans far
  have eqtilt(v)(vt:v∈D.atlas.tangentPlane (Y z)):‖Y z‖*|H (coordinateToEuclidean v)|≤K*H (Y z)*‖coordinateToEuclidean v‖:=by
    have ez:=tilt (Y z) (D.atlas.leaf_subset_regular xr (member z)) far (by rw [eq,abs_of_pos hy.1];exact hy.2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) xp.le)) 0 fm v vt
    rwa [sub_zero,eq,eq,abs_of_pos hy.1] at ez
  have mult:K*H (Y z)≤(1/4)*‖Y z‖:=calc
    _ ≤ K*(((1/4)/K)*‖Y z‖) :=mul_le_mul_of_nonneg_left (hy.2.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) xp.le)) kp.le
    _ = _ := by field_simp
  have kernel(v)(vt:v∈D.atlas.tangentPlane (Y z))(kill:P (coordinateToEuclidean v)=0):v=0:=by
    let u:=coordinateToEuclidean v
    have lo:‖u‖≤|H u|:=by simpa only [show P u=0 from kill,norm_zero,zero_add] using split u
    have bound:‖Y z‖*‖u‖≤(1/4*‖Y z‖)*‖u‖:=(mul_le_mul_of_nonneg_left lo xp.le).trans ((eqtilt v vt).trans (mul_le_mul_of_nonneg_right mult (norm_nonneg _)))
    have ze:‖u‖=0:=by
      by_contra ne
      have un:=lt_of_le_of_ne (norm_nonneg u) (Ne.symm ne)
      nlinarith only [bound,mul_pos xp un]
    simpa only [u,surfaceCartesian_toEuclidean,map_zero] using congrArg surfaceCartesianEquiv (norm_eq_zero.mp ze)
  obtain ⟨nc,nu,no⟩:=original_geometric_normal_in_physical_chart s rfl normal
  let N:=fun q:s.carrier=>ν (coordinateToEuclidean (s.position q))
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat xr (act x ▸ nf)
  let _:=D.atlas.intrinsicLeafTopology xr
  let Z:ℂ→IntrinsicBlowdownLeaf D.atlas x:=fun t=>⟨Y t,member t⟩
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer xr (fun q rq=>D.regular q rq.2) D.hits N nc nu no single
  have cZ:Continuous Z:=emb.continuous_iff.mpr Y.continuous
  obtain ⟨ay,my,tangent⟩:=D.atlas.a_continuous_primary_leaf_lift_of_an_analytic_projected_germ_is_an_actual_analytic_minimal_parametrization_with_all_derivatives_in_its_true_tangent_plane xr P Z cZ.continuousAt (fun t=>Complex.exp t*b) ((analyticAt_cexp.restrictScalars (𝕜:=ℝ)).mul analyticAt_const) proj kernel
  let F:=fderiv ℝ (Y:ℂ→E3) z
  have ez:= (sublinear_sep_exp_hasFDerivAt z).const_smul b
  have peq:(P ∘ Y) =ᶠ[𝓝 z] (fun t=>b • Complex.exp t):=by
    filter_upwards [proj] with t ht
    exact ht.trans (mul_comm _ _)
  have dP:P.comp F=b • sublinearSepExpDeriv z:=((P.hasFDerivAt.comp z ay.differentiableAt.hasFDerivAt).congr_of_eventuallyEq peq.symm).unique ez
  have pd(v:ℂ):P (F v)=b*(v*Complex.exp z):=by
    have cp:=congrArg (fun f:ℂ→L[ℝ]ℂ=>f v) dP
    change P (F v)=b*(sublinearSepExpDeriv z v) at cp
    rwa [sublinear_sep_expDeriv_apply] at cp
  have phys(v:ℂ):‖P (F v)‖=‖P (Y z)‖*‖v‖:=by
    rw [pd,proj.self_of_nhds,norm_mul,norm_mul,norm_mul];ring
  refine ⟨ay,my,?_,?_⟩
  · intro v w equal
    have p:=congrArg P equal
    change P (F v)=P (F w) at p
    rw [pd,pd] at p
    exact mul_right_cancel₀ (Complex.exp_ne_zero z) (mul_left_cancel₀ bn p)
  · intro v
    have vt:=eqtilt _ (tangent v)
    simp only [surfaceEuclidean_toCartesian] at vt
    have bound:=log_sheet_physical_height_direction_bound P H pn split kp.le hy.1 (norm_pos_iff.mp xp) (by linarith only [mult,xp]) vt (phys v)
    have dh: fderiv ℝ (H ∘ Y) z=H.comp F:=(H.hasFDerivAt.comp z ay.differentiableAt.hasFDerivAt).fderiv
    rw [dh]
    exact bound
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem every_actual_shallow_section_on_an_open_log_domain_has_analytic_normalized_height_with_zero_graph_mean_curvature_the_polynomial_minimal_equation_and_all_first_derivatives_controlled_by_height
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∃K>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
    ∀{R:ℝ},0<R → ∀{U:Set ℂ},IsOpen U → ∀Y:ℂ→E3,ContinuousOn Y U →
    (∀z∈U,Y z∈D.atlas.leaf x ∧ P (Y z)=Complex.exp z*(R:ℂ) ∧ B<‖Y z‖ ∧ h (Y z)∈Ioo (0:ℝ) (d*‖Y z‖)) →
    let f:=fun z=>h (Y z)/R
    ∀z∈U,AnalyticAt ℝ f z ∧ coordinateMeanCurvature (logarithmicGraph f) z=0 ∧ physicalLogMinimalEquation f z ∧
      ∀b:ℂ,|fderiv ℝ f z b|≤K*f z*‖b‖:=by
  intro P h
  let H:=innerSL ℝ n
  have act(q:E3):H q=h q:=real_inner_comm q n
  obtain ⟨B,bp,d,dp,K,kp,fields⟩:=every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height D flat normal
  refine ⟨B,bp,d,dp,K,kp,?_⟩
  intro x xr nf R rp U op Y cy data f z zu
  obtain ⟨G,land,eq⟩:=a_continuous_section_on_an_open_complex_domain_has_a_globally_continuous_same_image_representative_of_each_interior_germ op zu cy
  have gy:∀t,G t∈D.atlas.leaf x:=by intro t;obtain ⟨w,wu,e⟩:=land t;exact e ▸ (data w wu).1
  have g0:G z=Y z:=eq.eq_of_nhds
  have near:∀ᶠ t in 𝓝 z,P (G t)=Complex.exp t*(R:ℂ):=by filter_upwards [op.mem_nhds zu,eq] with t ht et;rw [et];exact (data t ht).2.1
  have gH:=fields x xr (by rwa [act]) G gy (R:ℂ) (Complex.ofReal_ne_zero.mpr rp.ne') z (by rw [g0];exact (data z zu).2.2.1) (by rw [g0,act];exact (data z zu).2.2.2) near
  obtain ⟨ag,mG,_,grad⟩:=gH
  have ay:AnalyticAt ℝ Y z:=ag.congr eq
  have mf:coordinateMeanCurvature (surfaceCartesianEquiv ∘ Y) z=0:=by
    have ge:(surfaceCartesianEquiv ∘ (G:ℂ→E3))=ᶠ[𝓝 z] (surfaceCartesianEquiv ∘ Y):=eq.fun_comp _
    exact (coordinateMeanCurvature_congr ge).symm.trans mG
  obtain ⟨af,mg,pde⟩:=the_precisely_normalized_physical_height_of_a_minimal_spatial_germ_with_scaled_exponential_plane_projection_has_zero_log_graph_mean_curvature_and_solves_the_polynomial_log_minimal_equation flat.1 rp ay mf (by filter_upwards [op.mem_nhds zu] with t ht;exact (data t ht).2.1)
  refine ⟨af,mg,pde,?_⟩
  intro b
  have sc:f=ᶠ[𝓝 z] (fun t=>R⁻¹ • (H ∘ G) t):=by
    filter_upwards [eq] with t e
    change h (Y t)/R=R⁻¹*H (G t)
    rw [act,e,div_eq_inv_mul]
  have dg:DifferentiableAt ℝ (H ∘ G) z:=H.differentiableAt.comp z ag.differentiableAt
  rw [sc.fderiv_eq]
  change |fderiv ℝ (R⁻¹ • (H ∘ G)) z b|≤_
  rw [(dg.hasFDerivAt.const_smul R⁻¹).fderiv,smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr rp)]
  apply (mul_le_mul_of_nonneg_left (grad b) (inv_pos.mpr rp).le).trans_eq
  change R⁻¹*(K*H (G z)*‖b‖)=K*(h (Y z)/R)*‖b‖
  rw [g0,act,div_eq_inv_mul];ring
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem every_positive_physical_primary_section_with_a_strictly_sublinear_power_height_bound_is_analytic_and_has_zero_log_graph_mean_curvature_above_a_uniform_logarithmic_radius
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {R ε β:ℝ}(rp:0<R)(ep:0<ε)(b1:β<1):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃X:ℝ,∃K>0,∀x∈D.L\D.P,¬IsFlatBlowdownPlane D.atlas n (h x) →
    ∀{U:Set ℂ},IsOpen U → ∀F:ℂ→E3,ContinuousOn F U →
    (∀z∈U,F z∈D.atlas.leaf x ∧ P (F z)=Complex.exp z*(R:ℂ) ∧ h (F z)∈Ioc (0:ℝ) (ε*R*Real.exp (β*z.re))) →
    ∀z∈U,X<z.re →
    let g:=fun w=>h (F w)/R
    AnalyticAt ℝ g z ∧ coordinateMeanCurvature (logarithmicGraph g) z=0 ∧ ∀v:ℂ,|fderiv ℝ g z v|≤K*g z*‖v‖:=by
  intro P h
  obtain ⟨B,bp,d,dp,K,kp,jet⟩:=every_actual_shallow_section_on_an_open_log_domain_has_analytic_normalized_height_with_zero_graph_mean_curvature_the_polynomial_minimal_equation_and_all_first_derivatives_controlled_by_height D flat normal
  let X:=max (Real.log (B/R)) (Real.log (ε/d)/(1-β))
  refine ⟨X,K,kp,?_⟩
  intro x xr nf U op F cf all z zu zx g
  let V:=U∩{w:ℂ|X<w.re}
  have cv:ContinuousOn F V:=cf.mono inter_subset_left
  have v:=jet x xr nf rp (op.inter (isOpen_lt continuous_const continuous_re)) F cv (by
    intro w hw
    obtain ⟨m,p,pos,ht⟩:=all w hw.1
    have large:X<w.re:=hw.2
    have rad:B<R*Real.exp w.re:=by
      have q:Real.log (B/R)<w.re:=(le_max_left _ _).trans_lt large
      have div:B/R<Real.exp w.re:=(Real.log_lt_iff_lt_exp (div_pos bp rp)).mp q
      simpa only [mul_comm R] using (div_lt_iff₀ rp).mp div
    have wide:R*Real.exp w.re≤‖F w‖:=by
      apply le_trans _ ((concentrationPlaneProjection_properties flat.1).2.2.1 _)
      rw [show P (F w)=_ from p,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le,mul_comm]
    have q:Real.log (ε/d)/(1-β)<w.re:=(le_max_right _ _).trans_lt large
    have rel:ε/d<Real.exp (w.re-β*w.re):=(Real.log_lt_iff_lt_exp (div_pos ep dp)).mp (by nlinarith only [(div_lt_iff₀ (sub_pos.mpr b1)).mp q])
    have decay:ε*Real.exp (β*w.re)<d*Real.exp w.re:=by
      rw [Real.exp_sub] at rel
      have r:=(div_lt_div_iff₀ dp (Real.exp_pos _)).mp rel
      linarith
    refine ⟨m,p,rad.trans_le wide,pos,ht.trans_lt ?_⟩
    calc
      ε*R*Real.exp (β*w.re)=(ε*Real.exp (β*w.re))*R:=by ring
      _<(d*Real.exp w.re)*R:=mul_lt_mul_of_pos_right decay rp
      _=d*(R*Real.exp w.re):=by ring
      _≤_:=mul_le_mul_of_nonneg_left wide dp.le)
  exact ⟨(v z ⟨zu,zx⟩).1,(v z ⟨zu,zx⟩).2.1,(v z ⟨zu,zx⟩).2.2.2⟩
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem on_a_genuine_positive_sublinear_primary_spiral_and_its_full_turn_pair_the_actual_cartesian_slope_and_cartesian_turn_difference_have_uniform_three_quarters_radial_decay_with_no_jet_assumptions
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(nf:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    {L R k τ ε:ℝ}(lp:0<L)(rp:0<R)(ep:0<ε)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(period:Complex.exp ((k:ℂ)*I)=1)(E:ℂ→E3):
    let P:=concentrationPlaneProjection flat.1
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=inner ℝ (E z) n
    let g(z:ℂ):=h z/R
    let f(z:ℂ):=g (z+k • I)
    let p:=materialCartesianSlopeOfLogHeight h R
    ContinuousOn E U →
    (∀z∈U,E z∈D.atlas.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
    CMLogSeparationPair f g U → CMLogSeparationPair (fun _=>0) g U →
    ∃X≥(2:ℝ),∃C>0,∀z:ℂ,X<z.re → -(z.re^2/(640*L^2))<τ*z.im → ∀t≥(0:ℝ),
      let w:=z+(t:ℂ)
      ‖p w‖≤(C*g z/Real.exp z.re)*Real.exp (-(3/4)*t) ∧
      ‖p w-p (w+k • I)‖≤(C*(g z-f z)/Real.exp z.re)*Real.exp (-(3/4)*t):=by
  intro P U h g f p ce all pair zero
  have kn:k≠0:=by intro e;rw [e,div_zero] at tk;exact lt_irrefl _ tk
  obtain ⟨X,K,kp,field⟩:=every_positive_physical_primary_section_with_a_strictly_sublinear_power_height_bound_is_analytic_and_has_zero_log_graph_mean_curvature_above_a_uniform_logarithmic_radius D flat normal rp ep (by norm_num:(5/8:ℝ)<1)
  apply on_a_signed_domain_the_genuine_cartesian_slope_and_its_actual_full_turn_difference_decay_at_three_quarters_rate_relative_to_the_separate_initial_height_and_separation (X₀:=X) lp sg tk rp kp.le period h pair zero
  let shift(z:ℂ):=z+k • I
  have inc:MapsTo shift U U:=fun _ hz=>primarySignedAngularDomain_turn kn hz
  have data(A:ℂ→E3)(which:A=E ∨ A=E ∘ shift):
      ∀z∈U,X<z.re → let a:=fun w=>inner ℝ (A w) n/R
        ContDiffAt ℝ ∞ a z ∧ coordinateMeanCurvature (logarithmicGraph a) z=0 ∧ ∀v:ℂ,|fderiv ℝ a z v|≤K*a z*‖v‖:=by
    have ca:ContinuousOn A U:=by rcases which with rfl|rfl;exact ce;exact ce.comp (continuous_id.add continuous_const).continuousOn inc
    have fields:=field x xr nf (primarySignedAngularDomain_open L k) A ca (by
      intro w hw
      rcases which with rfl|rfl
      · obtain ⟨m,proj,ht⟩:=all w hw
        exact ⟨m,proj,by simpa only [show (5/8)*w.re=5*w.re/8 by ring] using ht⟩
      · obtain ⟨m,proj,ht⟩:=all _ (inc hw)
        have re:(shift w).re=w.re:=by simp [shift]
        have per:Complex.exp (shift w)=Complex.exp w:=by simp [shift,Complex.exp_add,Complex.real_smul,period]
        exact ⟨m,proj.trans (by rw [per]),by change h (shift w)∈Ioc (0:ℝ) (ε*R*Real.exp ((5/8)*w.re));simpa only [re,show (5/8)*w.re=5*w.re/8 by ring] using ht⟩)
    intro z hz zx a
    obtain ⟨an,mean,grad⟩:=fields z hz zx
    exact ⟨an.contDiffAt,mean,grad⟩
  intro b mem
  rcases Set.mem_insert_iff.mp mem with rfl|e
  · exact data (E ∘ shift) (Or.inr rfl)
  · rw [Set.mem_singleton_iff.mp e];exact data E (Or.inl rfl)
end

section
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem on_every_actual_positive_blowdown_leaf_a_low_exterior_seed_has_a_proportional_horizontal_projection_section_with_height_at_most_eight_times_its_starting_height
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}(flat:IsFlatBlowdownPlane D.atlas n 0):
    ∃B>0,∃ρ>0,∃δ>0,∀y∈D.L\D.P,B<‖y‖ → ∀(P:E3→L[ℝ]ℂ)(T:E3→L[ℝ]ℝ),
      (∀v:E3,T v=inner ℝ v n) → (∀v:E3,‖v‖≤‖P v‖+|T v|) →
      (∀q∈D.atlas.leaf y,0<T q) → T y<δ*‖y‖ →
      ∃f:ball (P y) (ρ*‖y‖)→E3,Continuous f ∧ (∀b:ball (P y) (ρ*‖y‖),(b:ℂ)=P y → f b=y) ∧
        ∀b:ball (P y) (ρ*‖y‖),f b∈D.atlas.leaf y ∧ P (f b)=b ∧ T (f b)≤8*T y := by
  let A:=D.atlas
  obtain ⟨m,_,_,B,η,fm,_,bp,ep,ctl⟩:=every_unmarked_blowdown_has_an_exterior_equatorial_cone_on_which_all_original_material_satisfies_a_scale_invariant_curvature_bound s D.finer D.shrinks A D.singular D.regular D.hits D.outside
  obtain ⟨d,a₁,dp,domain,ap,disks⟩:=proportional_curvature_windows_give_same_leaf_gauss_disks_with_both_uniform_lower_chords_and_center_speed s D.finer A D.singular D.hits D.outside η 48 ep
  have parallel:=flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a D.shrinks D.finer A D.singular D.regular D.hits D.outside fm flat
  have equiv(v:E3):|inner ℝ v m|=|inner ℝ v n|:=by rcases parallel with rfl|neg;exact rfl;rw [neg,inner_neg_right,abs_neg]
  let r:=d/4
  have rp:0<r:=by dsimp [r];positivity
  refine ⟨B,bp,(a₁/2)*r,by positivity,min η (a₁*d/128),lt_min ep (by positivity),?_⟩
  intro y reg far P T act split pos small
  have yp:0<‖y‖:=bp.trans far
  have yn:y≠0:=norm_pos_iff.mp yp
  have low:T y<(a₁*d/128)*‖y‖:=small.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) yp.le)
  have cone:|inner ℝ y m|<η*‖y‖:=by
    rw [equiv,←act,abs_of_pos (pos _ (A.mem_leaf_self _))]
    exact small.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) yp.le)
  obtain ⟨Q,contained,chord,_⟩:=disks y reg yn (ctl _ far cone).2
  let c:=a₁*‖y‖
  let k:=c/2
  have kp:0<k:=half_pos (mul_pos ap (norm_pos_iff.mpr yn))
  have radius:(a₁/2*r)*‖y‖=k*r:=by dsimp [k,c];ring
  rw [radius]
  let Y:=coordinateToEuclidean ∘ Q.position
  let F:=P ∘ Y
  let H:=T ∘ Y
  have center:Y 0=y:=Q.center
  have f0:F 0=P y:=congrArg P center
  have h0:H 0=T y:=congrArg T center
  have sub:closedBall (0:ℂ) r⊆closedBall 0 d:=closedBall_subset_closedBall (by dsimp [r];linarith)
  have inside:closedBall (0:ℂ) r⊆ball 0 (1/4096):=sub.trans (closedBall_subset_ball domain)
  have cf(z:ℂ)(hz:z∈closedBall 0 r):ContDiffAt ℝ 1 F z:=
    P.contDiff.contDiffAt.comp z (coordinateToEuclidean.contDiff.contDiffAt.comp z (Q.analytic z (inside hz)).contDiffAt)
  have harmonic:HarmonicOnNhd H (ball 0 d):=fun z hz=>
    ((Q.harmonic z (ball_subset_ball domain.le hz)).comp_CLM coordinateToEuclidean).comp_CLM T
  obtain ⟨height,hslope⟩:=positive_harmonic_disk_quarter_height_chords dp harmonic
    (fun z hz=>pos _ (contained z (ball_subset_closedBall hz)))
  have tiny:64*H 0/d≤k:=by
    rw [h0]
    apply (div_le_iff₀ dp).mpr
    dsimp [k,c]
    linarith only [low,show a₁*d/128*‖y‖=(a₁*‖y‖/2)*d/64 by ring]
  have lower(u:ℂ)(hu:u∈closedBall 0 r)(v:ℂ)(hv:v∈closedBall 0 r):k*dist u v≤dist (F u) (F v):=by
    have ch:c*dist u v≤dist (Y u) (Y v):=chord u (sub hu) v (sub hv)
    have parts:dist (Y u) (Y v)≤dist (F u) (F v)+|H u-H v|:=by
      simpa only [dist_eq_norm,map_sub,F,H,comp_apply] using split (Y u-Y v)
    have dh:|H u-H v|≤k*dist u v:=(hslope v hv u hu).trans (mul_le_mul_of_nonneg_right tiny dist_nonneg)
    dsimp [k] at dh ⊢
    nlinarith only [ch,parts,dh]
  obtain ⟨J,cj,jprop,jlower⟩:=planar_chart_inverse_from_lower_chords rp kp
    (fun z hz=>(cf z hz).continuousAt.continuousWithinAt) (fun z hz=>cf z (ball_subset_closedBall hz)) lower
  have res:∃ f:ball (F 0) (k*r)→E3,Continuous f ∧
        (∀ b:ball (F 0) (k*r),(b:ℂ)=F 0 → f b=y) ∧
        ∀ b:ball (F 0) (k*r),f b∈A.leaf y ∧ P (f b)=b ∧ T (f b)≤8*T y := by
    have cy:ContinuousOn Y (ball 0 r):=coordinateToEuclidean.continuous.comp_continuousOn
      (Q.analytic.continuousOn.mono (ball_subset_closedBall.trans inside))
    refine ⟨Y ∘ J,cy.comp_continuous cj (fun b=>(jprop b).1),?_,?_⟩
    · intro b at0
      have eq:F (J b)=F 0 := (jprop b).2.trans at0
      have dl:=lower (J b) (ball_subset_closedBall (jprop b).1) 0 (mem_closedBall_self rp.le)
      rw [eq,dist_self] at dl
      have same:J b=0:=dist_le_zero.mp (nonpos_of_mul_nonpos_right dl kp)
      change Y (J b)=y
      rwa [same]
    · intro b
      have hb:=ball_subset_closedBall (jprop b).1
      refine ⟨contained _ (sub hb),(jprop b).2,?_⟩
      change H (J b)≤8*T y
      rw [←h0]
      exact height (J b) hb
  rwa [f0] at res
end

section
set_option maxHeartbeats 1050000
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem one_time_modulus_controls_the_multiplicative_height_of_normalized_primary_path_lifts_above_any_fixed_positive_inner_radius
    {s:PaperSurface}{a:ℕ→ℝ}(D:RawEndLimit s a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)
    (split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|){σ:ℝ}(sp:0<σ):
    ∃B>0,∃ρ>0,∀τ>0,∃A≥(1:ℝ),∃d>0,∀β:C(unitInterval,ℂ),β 0=1 → (∀u,σ≤‖β u‖) →
      (∀s t:unitInterval,dist s t<τ → dist (β s) (β t)<ρ) → ∀y∈D.L\D.P,B<‖P y‖ → inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃γ:C(unitInterval,E3),γ 0=y ∧ ∀t,γ t∈D.atlas.leaf y ∧ P (γ t)=β t*P y ∧ inner ℝ (γ t) n≤A*inner ℝ y n := by
  classical
  obtain ⟨B,bp,ρ,rp,δ,dp,chart⟩:=on_every_actual_positive_blowdown_leaf_a_low_exterior_seed_has_a_proportional_horizontal_projection_section_with_height_at_most_eight_times_its_starting_height D flat
  refine ⟨B/σ,div_pos bp sp,ρ*σ,mul_pos rp sp,?_⟩
  intro τ τp
  obtain ⟨k,_,lift⟩:=a_fixed_subdivision_of_one_base_path_propagates_one_sided_multiplicative_height_bounds_on_every_continuous_local_lift (ContinuousMap.id unitInterval) τp
  let A:ℝ:=8^k
  have a1:1≤A:=one_le_pow₀ (by norm_num)
  have ap:0<A:=zero_lt_one.trans_le a1
  refine ⟨A,a1,(δ*σ)/A,div_pos (mul_pos dp sp) ap,?_⟩
  intro β base ext modulus y yr far hy
  let h:=fun z:E3=>inner ℝ z n
  let H:=innerSL ℝ n
  have act(z:E3):H z=h z:=real_inner_comm z n
  have pos:∀z∈D.atlas.leaf y,0<h z:=(a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr hy.1.ne').resolve_right (fun bad=>hy.1.asymm (bad y (D.atlas.mem_leaf_self _)))
  let rel:=fun (u:unitInterval) (z:E3)=>z∈D.atlas.leaf y ∧ P z=β u*P y
  have start:rel 0 y:=⟨D.atlas.mem_leaf_self _,by rw [base,one_mul]⟩
  obtain ⟨γ,sy,lifts⟩:=lift rel h y (A:=8) (by norm_num) hy.1.le start (by
    intro t q info bound
    have ql:=info.1
    have pr:=info.2
    have drop:σ*‖P y‖≤‖q‖:=calc
      σ*‖P y‖≤‖β t‖*‖P y‖:=mul_le_mul_of_nonneg_right (ext t) (norm_nonneg _)
      _=‖P q‖:=by rw [pr,norm_mul]
      _≤‖q‖:=pn q
    have scale:B<σ*‖P y‖:=by simpa only [mul_comm σ] using (div_lt_iff₀ sp).mp far
    have bz:B<‖q‖:=scale.trans_le drop
    have low:H q<δ*‖q‖:=by
      rw [act]
      have init:h y<(δ*(σ*‖P y‖))/A:=by simpa only [div_mul_eq_mul_div,mul_assoc] using hy.2
      have mul:= (lt_div_iff₀ ap).mp init
      exact bound.trans_lt ((by simpa only [mul_comm (h y) A] using mul : A*h y<δ*(σ*‖P y‖)).trans_le (mul_le_mul_of_nonneg_left drop dp.le))
    have eq:D.atlas.leaf q=D.atlas.leaf y:=(D.atlas.leaf_eq_or_disjoint q y).resolve_right fun dis=>Set.disjoint_left.mp dis (D.atlas.mem_leaf_self _) ql
    obtain ⟨F,fc,center,sec⟩:=chart q (D.atlas.leaf_subset_regular yr ql) bz P H act (fun v=>by rw [act];exact split v) (fun v hv=>by rw [act];exact pos _ (eq ▸ hv)) low
    let U:=(ContinuousMap.id unitInterval) ⁻¹' ball t τ
    have into(j:unitInterval)(hj:j∈U):β j*P y∈ball (P q) (ρ*‖q‖):=by
      apply mem_ball.mpr
      rw [pr,dist_eq_norm,←sub_mul,norm_mul]
      have yp:0<‖P y‖:=(div_pos bp sp).trans far
      have hop:=mul_lt_mul_of_pos_right (show ‖β j-β t‖<ρ*σ by simpa only [dist_eq_norm] using modulus j t (mem_ball.mp hj)) yp
      rw [mul_assoc ρ] at hop
      exact hop.trans_le (mul_le_mul_of_nonneg_left drop rp.le)
    let f(j:unitInterval):E3:=if hj:j∈U then F ⟨β j*P y,into j hj⟩ else q
    have cs:Continuous (fun j:U=>(⟨β j.val*P y,into _ j.property⟩:ball (P q) (ρ*‖q‖))):=Continuous.subtype_mk ((β.continuous.comp continuous_subtype_val).mul continuous_const) _
    have cont:ContinuousOn f U:=by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (fc.comp cs).congr (fun j=>by simp [f,j.property])
    have ts:t∈U:=mem_ball_self τp
    refine ⟨f,cont,?_,?_⟩
    · rw [show f t=F ⟨β t*P y,into t ts⟩ from dite_eq_left ts];exact center _ pr.symm
    · intro j close
      have ju:j∈U:=mem_ball.mpr close
      rw [show f j=F ⟨β j*P y,into j ju⟩ from dite_eq_left ju]
      obtain ⟨leaf,proj,upper⟩:=sec (⟨β j*P y,into j ju⟩:ball (P q) (ρ*‖q‖))
      exact ⟨⟨eq ▸ leaf,proj⟩,by simpa only [act] using upper⟩)
  exact ⟨γ,sy,fun t=>⟨(lifts t).1.1,(lifts t).1.2,(lifts t).2⟩⟩
end

end TwoAxisHelicoid.Paper.RawEndLimit
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.one_time_modulus_controls_the_multiplicative_height_of_normalized_primary_path_lifts_above_any_fixed_positive_inner_radius
