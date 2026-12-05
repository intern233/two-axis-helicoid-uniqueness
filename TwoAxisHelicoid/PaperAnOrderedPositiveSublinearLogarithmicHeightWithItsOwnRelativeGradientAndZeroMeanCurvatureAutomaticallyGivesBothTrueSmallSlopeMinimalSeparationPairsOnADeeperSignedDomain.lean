import TwoAxisHelicoid.PaperAnActualMinimalLogGraphAndItsExactFullTurnTranslateHaveTheSamePhysicalMeanCurvatureAndBothNormalizedJetsFollowFromTheSingleUnshiftedGraph
import TwoAxisHelicoid.PaperTheActualPointwiseZeroMeanCurvatureOfALogarithmicMaterialGraphImpliesTheLogarithmicMinimalGraphEquationArbitrarilyCloseToItsConeBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem one_positive_sublinear_ordered_logarithmic_graph_with_its_actual_normalized_minimal_jet_generates_both_minimal_separation_pairs_on_a_single_deeper_signed_domain
    (g:ℂ→ℝ){L k ε K X:ℝ}(lp:0<L)(kn:k≠0)(period:Complex.exp ((k:ℂ)*I)=1)(kp:0≤K):
    let U:=primarySignedAngularDomain L k
    (∀z∈U,0<g z ∧ g z≤ε*Real.exp (5*z.re/8) ∧ g (z+k • I)<g z) →
    (∀z∈U,X<z.re → ContDiffAt ℝ ∞ g z ∧ coordinateMeanCurvature (logarithmicGraph g) z=0 ∧ ∀d:ℂ,|fderiv ℝ g z d|≤K*g z*‖d‖) →
    ∃Q:ℝ,0<Q ∧ primarySignedAngularDomain Q k⊆U ∧ CMLogSeparationPair (fun z=>g (z+k • I)) g (primarySignedAngularDomain Q k) ∧ CMLogSeparationPair (fun _=>0) g (primarySignedAngularDomain Q k):=by
  intro U heights jet
  have both:= the_actual_whole_turn_translate_of_a_logarithmic_graph_inherits_its_exact_mean_curvature_and_relative_height_derivative_from_the_unshifted_graph_on_the_same_signed_domain g kn period jet
  have lim:Tendsto (fun t:ℝ=>K*ε*Real.exp (-(3/8)*t)) atTop (𝓝 0):=by
    have high:Tendsto (fun t:ℝ=>(3/8:ℝ)*t) atTop atTop:=tendsto_id.const_mul_atTop (by norm_num)
    have low:=tendsto_neg_atTop_atBot.comp high
    simpa only [Function.comp_def,neg_mul,mul_zero] using (tendsto_const_nhds (x:=K*ε)).mul (Real.tendsto_exp_atBot.comp low)
  obtain ⟨T,rate⟩:=eventually_atTop.mp (lim.eventually_lt_const (by norm_num:0<(1/4:ℝ)))
  obtain ⟨τ,sg,tk⟩:∃τ:ℝ,(τ=1 ∨ τ= -1) ∧ 0<τ/k:=by
    rcases lt_or_gt_of_ne kn with h|h
    · exact ⟨-1,Or.inr rfl,div_pos_of_neg_of_neg (by norm_num) h⟩
    · exact ⟨1,Or.inl rfl,div_pos zero_lt_one h⟩
  let Q:=max (max X T) L
  have lq:L≤Q:=le_max_right _ _
  have qp:0<Q:=lp.trans_le lq
  let V:=primarySignedAngularDomain Q k
  let f(z:ℂ):=g (z+k • I)
  have inc:V⊆U:=primarySignedAngularDomain_antitone lp lq sg tk
  have op:IsOpen V:=primarySignedAngularDomain_open Q k
  have field(a:ℂ→ℝ)(ha:a∈({f,g}:Set (ℂ→ℝ)))(z:ℂ)(hz:z∈V):
      ContDiffAt ℝ 2 a z ∧ SublinearSepLogMinimal a z ∧ (fderiv ℝ a z 1)^2+(fderiv ℝ a z I)^2≤Real.exp (2*z.re)/4:=by
    have wide:Q<z.re:=by have cz:=primarySignedAngularDomain_real hz;linarith only [cz,qp]
    have zx:X<z.re:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt wide
    have zt:T≤z.re:=((le_max_right _ _).trans (le_max_left _ _)).trans wide.le
    obtain ⟨sm,eq,grad⟩:=both a ha z (inc hz) zx
    have two:ContDiffAt ℝ 2 a z:=sm.of_le (by simp)
    refine ⟨two,the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point two eq,?_⟩
    have ab:a z≤ε*Real.exp (5*z.re/8):=by
      rcases Set.mem_insert_iff.mp ha with rfl|gg
      · exact (heights z (inc hz)).2.2.le.trans (heights z (inc hz)).2.1
      · rw [Set.mem_singleton_iff.mp gg];exact (heights z (inc hz)).2.1
    have pos:0<Real.exp z.re:=Real.exp_pos _
    have frac:K*(ε*Real.exp (5*z.re/8))/Real.exp z.re = K*ε*Real.exp (-(3/8)*z.re):=by
      rw [show -(3/8)*z.re=5*z.re/8-z.re by ring,Real.exp_sub];ring
    have small:K*a z≤Real.exp z.re/4:=by
      have q:K*(ε*Real.exp (5*z.re/8))/Real.exp z.re≤1/4:=frac ▸ (rate _ zt).le
      calc K*a z≤K*(ε*Real.exp (5*z.re/8)):=mul_le_mul_of_nonneg_left ab kp
           _≤(1/4)*Real.exp z.re:=(div_le_iff₀ pos).mp q
           _=_:=by ring
    have sqb(d:ℂ)(nd:‖d‖=1):(fderiv ℝ a z d)^2 ≤ (Real.exp z.re/4)^2:=by
      have v:|fderiv ℝ a z d|≤Real.exp z.re/4:=(by simpa only [nd,mul_one] using grad d : |fderiv ℝ a z d|≤K*a z).trans small
      simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) (by positivity:0≤Real.exp z.re/4)).mpr v)
    have aa:=sqb 1 norm_one
    have bb:=sqb I Complex.norm_I
    rw [show 2*z.re=z.re+z.re by ring,Real.exp_add]
    nlinarith [sq_nonneg (Real.exp z.re)]
  have fa:=field f (by simp)
  have ga:=field g (by simp)
  refine ⟨Q,qp,inc,⟨op,fun z hz=>(fa z hz).1,fun z hz=>(ga z hz).1,fun z hz=>(fa z hz).2.1,fun z hz=>(ga z hz).2.1,fun z hz=>(fa z hz).2.2,fun z hz=>(ga z hz).2.2,fun z hz=>(heights z (inc hz)).2.2⟩,?_⟩
  exact ⟨op,fun _ _=>contDiffAt_const,fun z hz=>(ga z hz).1,fun _ _=>by
    have fx:sublinearSepLogFluxX (fun _=>0)=(fun _=>0):=by funext q;simp [sublinearSepLogFluxX]
    have fy:sublinearSepLogFluxY (fun _=>0)=(fun _=>0):=by funext q;simp [sublinearSepLogFluxY]
    simp [SublinearSepLogMinimal,fx,fy],fun z hz=>(ga z hz).2.1,fun _ _=>by simp;positivity,fun z hz=>(ga z hz).2.2,fun z hz=>(heights z (inc hz)).1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_positive_sublinear_ordered_logarithmic_graph_with_its_actual_normalized_minimal_jet_generates_both_minimal_separation_pairs_on_a_single_deeper_signed_domain
