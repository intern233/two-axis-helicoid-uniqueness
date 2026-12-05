import TwoAxisHelicoid.PaperTheDivergenceFormLogarithmicMinimalSurfaceEquationItselfImpliesThePrecisePolynomialPhysicalEquationForEverySmoothHeightGerm
import TwoAxisHelicoid.PaperThePhysicalHeightOfAnActualAnalyticMinimalSpatialParametrizationInExponentialNormalPlaneCoordinatesSatisfiesTheTrueLogarithmicMinimalGraphEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix ContDiff
theorem the_precisely_normalized_physical_height_of_a_minimal_spatial_germ_with_scaled_exponential_plane_projection_has_zero_log_graph_mean_curvature_and_solves_the_polynomial_log_minimal_equation
    {n:E3}(unit:‖n‖=1){Y:ℂ→E3}{z:ℂ}{R:ℝ}(rp:0<R)(ay:AnalyticAt ℝ Y z)
    (minimal:coordinateMeanCurvature (surfaceCartesianEquiv ∘ Y) z=0)
    (proj:∀ᶠ t in 𝓝 z,concentrationPlaneProjection unit (Y t)=Complex.exp t*(R:ℂ)):
    let h:=fun t=>inner ℝ (Y t) n/R
    AnalyticAt ℝ h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ physicalLogMinimalEquation h z:=by
  intro h
  let V:=fun t:ℂ=>R⁻¹ • Y t
  have va:AnalyticAt ℝ V z:=(analyticAt_const (v:=R⁻¹)).smul ay
  have vm:coordinateMeanCurvature (surfaceCartesianEquiv ∘ V) z=0:=by
    simpa only [V,Function.comp_def,map_smul,sub_zero] using coordinate_minimal_dilation_translation (a:=R⁻¹) (inv_ne_zero rp.ne') 0 minimal
  have vp:∀ᶠ t in 𝓝 z,concentrationPlaneProjection unit (V t)=Complex.exp t:=by
    filter_upwards [proj] with t pt
    change concentrationPlaneProjection unit (R⁻¹ • Y t)=_
    rw [map_smul,pt,Complex.real_smul,Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr rp.ne']
  have he(t:ℂ):inner ℝ (V t) n=h t:=by dsimp only [V,h];rw [real_inner_smul_left,div_eq_inv_mul]
  have same:(fun t=>inner ℝ (V t) n)=h:=funext he
  obtain ⟨ah,pde⟩:=the_true_height_of_any_analytic_minimal_spatial_germ_projected_by_the_complex_exponential_solves_the_logarithmic_minimal_graph_equation unit va vm vp
  rw [same] at ah pde
  obtain ⟨T,coords⟩:=the_signed_cartesian_frame_of_a_genuine_column_is_a_global_orthogonal_spatial_isometry unit (e:=-1) (Or.inr rfl)
  let E:=paperRotationCoordinates T
  have frame(x:E3):E (surfaceCartesianEquiv x)=signedTrueColumnCartesianFrame unit (-1) x:=by
    change surfaceCartesianEquiv (T (coordinateToEuclidean (surfaceCartesianEquiv x)))=_
    rw [surfaceEuclidean_toCartesian,coords,surfaceCartesian_toEuclidean]
  have gram:(fun t:ℂ=>0+E ((surfaceCartesianEquiv ∘ V) t)) =ᶠ[𝓝 z] logarithmicGraph h:=by
    filter_upwards [vp] with t pt
    rw [zero_add,Function.comp_apply,frame]
    change ![(concentrationPlaneProjection unit (V t)).re,(concentrationPlaneProjection unit (V t)).im,-(-1:ℝ)*inner ℝ (V t) n]=![(Complex.exp t).re,(Complex.exp t).im,h t]
    rw [pt,neg_neg,one_mul,he]
  have zero:=coordinate_minimal_orthogonal_affine E (paperRotationCoordinates_inner T) (0:Fin 3→ℝ) vm
  exact ⟨ah,(coordinateMeanCurvature_congr gram).symm.trans zero,the_divergence_form_logarithmic_minimal_graph_equation_implies_the_exact_nondegenerate_polynomial_physical_height_equation ah.contDiffAt pde⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_precisely_normalized_physical_height_of_a_minimal_spatial_germ_with_scaled_exponential_plane_projection_has_zero_log_graph_mean_curvature_and_solves_the_polynomial_log_minimal_equation
