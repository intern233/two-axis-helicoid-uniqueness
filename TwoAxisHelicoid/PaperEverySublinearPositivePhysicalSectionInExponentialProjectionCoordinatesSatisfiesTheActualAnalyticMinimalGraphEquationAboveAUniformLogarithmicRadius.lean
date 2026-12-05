import TwoAxisHelicoid.PaperAnyActualShallowSectionOnAnOpenLogarithmicDomainHasAnalyticNormalizedHeightSolvingThePhysicalMinimalEquationWithFirstDerivativeBoundedByItsHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem every_positive_physical_primary_section_with_a_strictly_sublinear_power_height_bound_is_analytic_and_has_zero_log_graph_mean_curvature_above_a_uniform_logarithmic_radius
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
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
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_positive_physical_primary_section_with_a_strictly_sublinear_power_height_bound_is_analytic_and_has_zero_log_graph_mean_curvature_above_a_uniform_logarithmic_radius
