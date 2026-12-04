import TwoAxisHelicoid.PaperCompactPostcomposedTwoJets
import TwoAxisHelicoid.PaperCompactJacobiMetricJetLimit
import TwoAxisHelicoid.PaperPhysicalFirstFundamentalForm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open DifferentialGeometry.Analysis
open scoped Topology ContDiff TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 3000000

def separatorInducedCoefficients (X:ℂ→E3) (z:ℂ):SeparatorBilin:=physicalBilinearForm (fderiv ℝ X z)

theorem separatorInducedCoefficients_smoothOn {X:ℂ→E3} {U:Set ℂ} (op:IsOpen U)
    (sm:ContDiffOn ℝ ∞ X U):ContDiffOn ℝ ∞ (separatorInducedCoefficients X) U:=
  physicalBilinearForm_smooth.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen op).mp sm).2

theorem separatorInducedMetricJet_continuousOn {X:ℂ→E3} {U:Set ℂ} (op:IsOpen U)
    (sm:ContDiffOn ℝ ∞ X U):ContinuousOn (separatorPhysicalMetricJet (separatorInducedCoefficients X)) U:=by
  have cf:=separatorInducedCoefficients_smoothOn op sm
  have cg:ContDiffOn ℝ ∞ (coefficientGram (separatorInducedCoefficients X)) U:=
    contDiffOn_coefficientGram cf
  exact cf.continuousOn.prodMk (smoothOn_planar_two_jet op cg).continuousOn

theorem separatorInducedCoefficients_symmetric (X:ℂ→E3)(z v w:ℂ):
    separatorInducedCoefficients X z v w=separatorInducedCoefficients X z w v:=by
  change inner ℝ (fderiv ℝ X z v) (fderiv ℝ X z w)=_
  exact real_inner_comm (fderiv ℝ X z w) (fderiv ℝ X z v)

/-- The physical first fundamental forms and their curvature jets converge
on a compact set for smooth convergence of the actual physical maps. -/
theorem compact_physical_metric_jets_from_smooth_maps
    {ι:Type*} (l:Filter ι) {X:ι→ℂ→E3} {W:ℂ→E3} {K U:Set ℂ}
    (kc:IsCompact K) (op:IsOpen U) (sub:K⊆U) (sw:ContDiffOn ℝ ∞ W U)
    (sx:∀ᶠ j in l, ContDiffOn ℝ ∞ (X j) U)
    (conv:∀ n:ℕ, TendstoUniformlyOn (fun j=>iteratedFDeriv ℝ n (X j)) (iteratedFDeriv ℝ n W) l K):
    TendstoUniformlyOn (fun j=>separatorPhysicalMetricJet (separatorInducedCoefficients (X j)))
      (separatorPhysicalMetricJet (separatorInducedCoefficients W)) l K := by
  have der:=compact_uniform_jets_of_first_derivatives conv
  have dW:=((contDiffOn_infty_iff_fderiv_of_isOpen op).mp sw).2
  have dX:=sx.mono (fun j sj=>((contDiffOn_infty_iff_fderiv_of_isOpen op).mp sj).2)
  have cval:=compact_uniform_postcomposition_at_limit_jets l kc
    (compact_uniform_values_of_zero_jets (der 0)) (dW.continuousOn.mono sub) physicalBilinearForm
    (fun _ _=>physicalBilinearForm_smooth.continuous.continuousAt)
  let φ: (ℂ→L[ℝ]E3)→(Fin (Module.finrank ℝ ℂ)→Fin (Module.finrank ℝ ℂ)→ℝ) :=
    (coefficientGramCLM ℂ) ∘ physicalBilinearForm
  have sf:ContDiff ℝ ∞ φ:=(coefficientGramCLM ℂ).contDiff.comp physicalBilinearForm_smooth
  have cfull:=compact_uniform_postcomposition_of_two_jets l sf kc op sub dW dX (compact_uniform_two_jet_of_all_derivatives der)
  exact same_filter_uniform_product cval cfull

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_physical_metric_jets_from_smooth_maps
