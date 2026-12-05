import TwoAxisHelicoid.PaperTheTrueLogarithmicMinimalGraphEquationAndCartesianSlopeBoundAreInvariantUnderVerticalSheetTranslationAndSignedAngularReflection
import TwoAxisHelicoid.PaperTheActualPointwiseZeroMeanCurvatureOfALogarithmicMaterialGraphImpliesTheLogarithmicMinimalGraphEquationArbitrarilyCloseToItsConeBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem adding_a_real_constant_preserves_both_components_of_the_logarithmic_minimal_graph_flux (h:ℂ→ℝ)(b:ℝ):
    sublinearSepLogFluxX (fun z=>h z+b)=sublinearSepLogFluxX h ∧
    sublinearSepLogFluxY (fun z=>h z+b)=sublinearSepLogFluxY h:=by
  constructor <;> funext z <;> simp only [sublinearSepLogFluxX,sublinearSepLogFluxY,sublinearSepLogWeight,fderiv_add_const]
theorem all_angular_offsets_and_vertical_translations_preserve_the_exact_logarithmic_minimal_graph_jets_and_true_cartesian_gradient_bound
    (h:ℂ→ℝ)(t b:ℝ)(z:ℂ)
    (true:ContDiffAt ℝ 2 h (z+t • I) ∧ SublinearSepLogMinimal h (z+t • I) ∧
      sublinearSepGradSq h (z+t • I)≤Real.exp (2*(z+t • I).re)/4):
    let g:=fun w:ℂ=>h (w+t • I)+b
    ContDiffAt ℝ 2 g z ∧ SublinearSepLogMinimal g z ∧ sublinearSepGradSq g z≤Real.exp (2*z.re)/4:=by
  intro g
  have atI:t • I=(⟨0,t⟩:ℂ):=by apply Complex.ext <;> simp
  have sg:ContDiffAt ℝ 2 (fun w:ℂ=>h (w+t • I)) z:=true.1.comp z (contDiffAt_id.add contDiffAt_const)
  obtain ⟨fx,fy⟩:=adding_a_real_constant_preserves_both_components_of_the_logarithmic_minimal_graph_flux (cmAngularTranslate t h) b
  have eq:(fun w:ℂ=>h (w+t • I)+b)=fun w=>cmAngularTranslate t h w+b:=by simp only [cmAngularTranslate,atI]
  refine ⟨sg.add contDiffAt_const,?_,?_⟩
  · change SublinearSepLogMinimal (fun w:ℂ=>h (w+t • I)+b) z
    rw [eq]
    unfold SublinearSepLogMinimal
    rw [fx,fy]
    apply (signed_angular_reflection_and_true_sheet_translation_preserve_both_the_logarithmic_minimal_graph_equation_and_its_physical_slope h t z).1.mpr
    simpa only [atI] using true.2.1
  · change sublinearSepGradSq (fun w:ℂ=>h (w+t • I)+b) z≤_
    have reEq:(z+t • I).re=z.re:=by rw [atI];simp
    simpa only [sublinearSepGradSq,fderiv_add_const,fderiv_comp_add_right,reEq] using true.2.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_angular_offsets_and_vertical_translations_preserve_the_exact_logarithmic_minimal_graph_jets_and_true_cartesian_gradient_bound
