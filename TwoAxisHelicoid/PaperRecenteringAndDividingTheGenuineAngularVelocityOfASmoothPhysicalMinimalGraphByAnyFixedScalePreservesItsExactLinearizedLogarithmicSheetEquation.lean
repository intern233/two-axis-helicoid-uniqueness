import TwoAxisHelicoid.PaperEachLocallyBoundedNormalizationOfTheAngularVelocityOfActualShallowPhysicalMinimalGraphsOnMovingLogarithmicWindowsHasAContinuousLocallyUniformLimitWithoutAssumingAnyAngularDerivativeBoundsOfHigherOrder
import TwoAxisHelicoid.PaperTheTrueAngularVelocityOfEverySmoothPhysicalMinimalLogarithmicSheetSolvesTheExactLinearEllipticEquationWithItsActualPrincipalAndDriftCoefficients
import TwoAxisHelicoid.PaperParabolicOperatorLinearity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_actual_logarithmic_sheet_operator_commutes_with_arbitrary_coordinate_translations
    (a:ℂ→Fin 2→Fin 2→ℝ)(b:ℂ→Fin 2→ℝ)(g:ℂ→ℝ)(w z:ℂ):
    parabolicOp (fun x=>a (w+x)) (fun x=>b (w+x)) (fun x=>g (w+x)) z=parabolicOp a b g (w+z):=by
  have op(j:Fin 2)(f:ℂ→ℝ):parabolicD j (fun x=>f (w+x))=fun x=>parabolicD j f (w+x):=by
    funext x
    rw [parabolicD,fderiv_comp_add_left]
    rfl
  simp only [parabolicOp,op]
theorem the_recentered_normalized_physical_angular_velocity_satisfies_the_exact_translated_linearized_minimal_sheet_equation
    (h:ℂ→ℝ)(w:ℂ)(a:ℝ){U:Set ℂ}(op:IsOpen U)
    (field:∀z∈U,ContDiffAt ℝ ∞ h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0)
    (z:ℂ)(mem:w+z∈U):
    ContDiffAt ℝ ∞ (normalizedMaterialAngularVelocity h w a) z ∧
      parabolicOp (fun x=>logSheetPrincipal h (w+x)) (fun x=>logSheetDrift h h (w+x)) (normalizedMaterialAngularVelocity h w a) z=0:=by
  let g:=parabolicD 1 h
  let G(x:ℂ):=g (w+x)
  have ag:(fun x=>a⁻¹*G x)=normalizedMaterialAngularVelocity h w a:=by
    funext x;change a⁻¹*(fderiv ℝ h (w+x) I)=fderiv ℝ h (w+x) I/a
    rw [div_eq_inv_mul]
  have gs:ContDiffAt ℝ ∞ G z:=(parabolicD_smooth_infty (field _ mem).1 1).comp z (contDiffAt_const.add contDiffAt_id)
  have eq:=the_actual_logarithmic_sheet_operator_commutes_with_arbitrary_coordinate_translations (logSheetPrincipal h) (logSheetDrift h h) g w z
  have known:=the_genuine_angular_velocity_of_every_smooth_physical_minimal_logarithmic_graph_solves_its_exact_linearized_equation_without_a_conformal_projection_or_a_preselected_angular_sign h op field mem
  change parabolicOp _ _ G z=parabolicOp _ _ (parabolicD 1 h) (w+z) at eq
  rw [known] at eq
  rw [←ag]
  refine ⟨contDiffAt_const.mul gs,?_⟩
  have scale:=parabolicOp_linear_sub (fun x=>logSheetPrincipal h (w+x)) (fun x=>logSheetDrift h h (w+x)) a⁻¹ (gs.of_le (by norm_num)) (contDiffAt_const (c:=(0:ℝ)))
  have zero:parabolicOp (fun x=>logSheetPrincipal h (w+x)) (fun x=>logSheetDrift h h (w+x)) (fun _=>0) z=0:=by
    have d(j:Fin 2):parabolicD j (fun _=>0)=fun _=>0:=by funext x;simp [parabolicD]
    simp only [parabolicOp,d,mul_zero,Finset.sum_const_zero,add_zero]
  simpa only [sub_zero,eq,zero,mul_zero] using scale
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_recentered_normalized_physical_angular_velocity_satisfies_the_exact_translated_linearized_minimal_sheet_equation
