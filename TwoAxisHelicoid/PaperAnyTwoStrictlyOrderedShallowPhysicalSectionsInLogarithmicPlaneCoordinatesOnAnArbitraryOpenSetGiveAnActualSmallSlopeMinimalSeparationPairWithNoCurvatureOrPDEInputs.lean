import TwoAxisHelicoid.PaperAnyActualShallowSectionOnAnOpenLogarithmicDomainHasAnalyticNormalizedHeightSolvingThePhysicalMinimalEquationWithFirstDerivativeBoundedByItsHeight
import TwoAxisHelicoid.PaperOnEverySufficientlyWideLogarithmicTubeTheRelativeSeparationOfTwoOrderedPhysicalMinimalGraphsGrowsByAtMostAnyPrescribedSmallPowerOfThePhysicalRadiusRatio
import TwoAxisHelicoid.PaperTheActualPointwiseZeroMeanCurvatureOfALogarithmicMaterialGraphImpliesTheLogarithmicMinimalGraphEquationArbitrarilyCloseToItsConeBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem two_ordered_genuine_shallow_primary_sections_in_exponential_projection_coordinates_form_a_small_slope_logarithmic_minimal_pair_on_their_whole_open_domain
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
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
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_ordered_genuine_shallow_primary_sections_in_exponential_projection_coordinates_form_a_small_slope_logarithmic_minimal_pair_on_their_whole_open_domain
