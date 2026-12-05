import TwoAxisHelicoid.PaperEveryPaidNormalizedOrderedLogarithmicSectionOfAGenuineEmbeddedHarmonicDiskHasAnActualUniformHorizontalHolomorphicCoordinateBudgetForItsOriginalProjectedFullTurn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem the_actual_whole_turn_translate_of_a_logarithmic_graph_inherits_its_exact_mean_curvature_and_relative_height_derivative_from_the_unshifted_graph_on_the_same_signed_domain
    (g:ℂ→ℝ){L k K X:ℝ}(kn:k≠0)(period:Complex.exp ((k:ℂ)*I)=1):
    let U:=primarySignedAngularDomain L k
    (∀z∈U,X<z.re → ContDiffAt ℝ ∞ g z ∧ coordinateMeanCurvature (logarithmicGraph g) z=0 ∧ ∀d:ℂ,|fderiv ℝ g z d|≤K*g z*‖d‖) →
    ∀a∈({fun z=>g (z+k • I),g}:Set (ℂ→ℝ)),∀z∈U,X<z.re → ContDiffAt ℝ ∞ a z ∧ coordinateMeanCurvature (logarithmicGraph a) z=0 ∧ ∀d:ℂ,|fderiv ℝ a z d|≤K*a z*‖d‖:=by
  intro U jets a ha z hz zx
  simp only [mem_insert_iff,mem_singleton_iff] at ha
  rcases ha with rfl|rfl
  · let p:=k • I
    have r:(z+p).re=z.re:=by simp [p]
    have hj:=jets (z+p) (primarySignedAngularDomain_turn kn hz) (r ▸ zx)
    have shift:logarithmicGraph (fun w=>g (w+p))=fun w=>logarithmicGraph g (w+p):=by
      funext w
      simp only [logarithmicGraph]
      have ex:Complex.exp (w+p)=Complex.exp w:=by simp [p,Complex.exp_add,Complex.real_smul,period]
      rw [ex]
    refine ⟨(by simpa only [Function.comp_def] using (hj.1.comp z (contDiffAt_id.add contDiffAt_const) : ContDiffAt ℝ ∞ (g∘fun w=>w+p) z)),?_,?_⟩
    · change coordinateMeanCurvature (logarithmicGraph (fun w=>g (w+p))) z=0
      rw [shift]
      simpa only [coordinateMeanCurvature,fderiv_comp_add_right,iteratedFDeriv_comp_add_right] using hj.2.1
    · intro d
      simpa only [fderiv_comp_add_right] using hj.2.2 d
  · exact jets z hz zx
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_whole_turn_translate_of_a_logarithmic_graph_inherits_its_exact_mean_curvature_and_relative_height_derivative_from_the_unshifted_graph_on_the_same_signed_domain
