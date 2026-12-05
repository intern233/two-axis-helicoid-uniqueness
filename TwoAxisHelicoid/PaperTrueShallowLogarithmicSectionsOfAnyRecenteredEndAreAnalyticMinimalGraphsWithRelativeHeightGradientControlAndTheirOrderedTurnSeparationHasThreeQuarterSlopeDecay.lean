import TwoAxisHelicoid.PaperOnEachActualShallowLogDomainOfAnArbitrarilyRecenteredNonflatEndTheSpatialSectionIsAnalyticMinimalAndItsLogarithmicHeightGradientIsBoundedByItsHeight
import TwoAxisHelicoid.PaperTrueHorizontalProjectionDisksAndTangentTiltInSpatialCoordinatesBasedAtAnyAffineFlatFaceOfAnUnmarkedSurface
import TwoAxisHelicoid.PaperUnmarkedBlowdownSpiralHarmonicCharts
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff
theorem every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(_normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let H:=innerSL ℝ n
    ∃B>0,∃d>0,∃K>0,∀x∈D.L\D.P,¬D.flatPlane n (H x) →
      ∀Y:C(ℂ,E3),(∀z,Y z∈D.leaf x) → ∀(b:ℂ),b≠0 → ∀z:ℂ,B<‖Y z‖ →
      H (Y z)∈Ioo (0:ℝ) (d*‖Y z‖) → (∀ᶠ t in 𝓝 z,P (Y t)=Complex.exp t*b) →
      AnalyticAt ℝ (Y:ℂ→E3) z ∧ coordinateMeanCurvature (surfaceCartesianEquiv ∘ Y) z=0 ∧ Injective (fderiv ℝ (Y:ℂ→E3) z) ∧
      ∀v:ℂ,|fderiv ℝ (H ∘ Y) z v|≤K*H (Y z)*‖v‖ := by
  exact D.every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height_of_true_relative_tilt flat (D.in_relative_coordinates_the_true_tangent_tilt_over_a_flat_face_is_bounded_by_its_relative_height_and_one_quarter flat)


theorem every_actual_shallow_section_on_an_open_log_domain_has_analytic_normalized_height_with_zero_graph_mean_curvature_the_polynomial_minimal_equation_and_all_first_derivatives_controlled_by_height
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃B>0,∃d>0,∃K>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
    ∀{R:ℝ},0<R → ∀{U:Set ℂ},IsOpen U → ∀Y:ℂ→E3,ContinuousOn Y U →
    (∀z∈U,Y z∈D.leaf x ∧ P (Y z)=Complex.exp z*(R:ℂ) ∧ B<‖Y z‖ ∧ h (Y z)∈Ioo (0:ℝ) (d*‖Y z‖)) →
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
  have gy:∀t,G t∈D.leaf x:=by intro t;obtain ⟨w,wu,e⟩:=land t;exact e ▸ (data w wu).1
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

theorem every_positive_physical_primary_section_with_a_strictly_sublinear_power_height_bound_is_analytic_and_has_zero_log_graph_mean_curvature_above_a_uniform_logarithmic_radius
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {R ε β:ℝ}(rp:0<R)(ep:0<ε)(b1:β<1):
    let P:=concentrationPlaneProjection flat.1
    let h:=fun q:E3=>inner ℝ q n
    ∃X:ℝ,∃K>0,∀x∈D.L\D.P,¬D.flatPlane n (h x) →
    ∀{U:Set ℂ},IsOpen U → ∀F:ℂ→E3,ContinuousOn F U →
    (∀z∈U,F z∈D.leaf x ∧ P (F z)=Complex.exp z*(R:ℂ) ∧ h (F z)∈Ioc (0:ℝ) (ε*R*Real.exp (β*z.re))) →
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

theorem on_a_genuine_positive_sublinear_primary_spiral_and_its_full_turn_pair_the_actual_cartesian_slope_and_cartesian_turn_difference_have_uniform_three_quarters_radial_decay_with_no_jet_assumptions
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n:E3}
    (flat:D.flatPlane n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {x:E3}(xr:x∈D.L\D.P)(nf:¬D.flatPlane n (inner ℝ x n))
    {L R k τ ε:ℝ}(lp:0<L)(rp:0<R)(ep:0<ε)(sg:τ=1 ∨ τ= -1)(tk:0<τ/k)(period:Complex.exp ((k:ℂ)*I)=1)(E:ℂ→E3):
    let P:=concentrationPlaneProjection flat.1
    let U:=primarySignedAngularDomain L k
    let h(z:ℂ):=inner ℝ (E z) n
    let g(z:ℂ):=h z/R
    let f(z:ℂ):=g (z+k • I)
    let p:=materialCartesianSlopeOfLogHeight h R
    ContinuousOn E U →
    (∀z∈U,E z∈D.leaf x ∧ P (E z)=Complex.exp z*(R:ℂ) ∧ h z∈Ioc (0:ℝ) (ε*R*Real.exp (5*z.re/8))) →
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
end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_exterior_shallow_logarithmic_section_of_an_actual_nonflat_primary_leaf_is_an_analytic_minimal_immersion_with_logarithmic_height_gradient_bounded_by_its_true_height
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_actual_shallow_section_on_an_open_log_domain_has_analytic_normalized_height_with_zero_graph_mean_curvature_the_polynomial_minimal_equation_and_all_first_derivatives_controlled_by_height
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.every_positive_physical_primary_section_with_a_strictly_sublinear_power_height_bound_is_analytic_and_has_zero_log_graph_mean_curvature_above_a_uniform_logarithmic_radius
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.on_a_genuine_positive_sublinear_primary_spiral_and_its_full_turn_pair_the_actual_cartesian_slope_and_cartesian_turn_difference_have_uniform_three_quarters_radial_decay_with_no_jet_assumptions
