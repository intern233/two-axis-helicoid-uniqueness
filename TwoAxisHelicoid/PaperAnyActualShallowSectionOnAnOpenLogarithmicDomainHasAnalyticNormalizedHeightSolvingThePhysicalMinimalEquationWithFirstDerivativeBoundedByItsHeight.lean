import TwoAxisHelicoid.PaperARealAnalyticSpatialMinimalGermWithScaledExponentialPlaneProjectionHasTheActualPolynomialMinimalGraphEquationAndZeroGraphMeanCurvatureForItsPreciselyNormalizedHeight
import TwoAxisHelicoid.PaperGenuinePrimaryLogarithmicGermsAboveTheExteriorFlatLevelAreAnalyticMinimalImmersionsWithEveryLogHeightDerivativeControlledByTheActualHeight
import TwoAxisHelicoid.PaperEveryContinuousPhysicalSectionOnAnOpenComplexDomainHasAtEachPointAGloballyContinuousSameImageRepresentativeOfItsLocalGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem every_actual_shallow_section_on_an_open_log_domain_has_analytic_normalized_height_with_zero_graph_mean_curvature_the_polynomial_minimal_equation_and_all_first_derivatives_controlled_by_height
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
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
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_shallow_section_on_an_open_log_domain_has_analytic_normalized_height_with_zero_graph_mean_curvature_the_polynomial_minimal_equation_and_all_first_derivatives_controlled_by_height
