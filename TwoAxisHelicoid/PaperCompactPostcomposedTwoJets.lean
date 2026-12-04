import TwoAxisHelicoid.PaperProlongPhysicalTwoJets
import TwoAxisHelicoid.PaperUniformJetPostcomposition
import TwoAxisHelicoid.PaperConvertUniformPhysicalJets

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open DifferentialGeometry.Analysis
open scoped Topology ContDiff

theorem smoothOn_planar_two_jet {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u:ℂ→V} {U:Set ℂ} (op:IsOpen U) (su:ContDiffOn ℝ ∞ u U):
    ContDiffOn ℝ ∞ (jet2 u) U:=by
  have du:ContDiffOn ℝ ∞ (fderiv ℝ u) U:=((contDiffOn_infty_iff_fderiv_of_isOpen op).mp su).2
  have ddu:=((contDiffOn_infty_iff_fderiv_of_isOpen op).mp du).2
  exact su.prodMk (du.prodMk ddu)

/-- A fixed smooth expression preserves locally uniform convergence
of the entire two-jet on the original filter. -/
theorem compact_uniform_postcomposition_of_two_jets
    {ι V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (l:Filter ι) {u:ι→ℂ→V} {v:ℂ→V} {φ:V→W} (sf:ContDiff ℝ ∞ φ)
    {K U:Set ℂ} (kc:IsCompact K) (op:IsOpen U) (sub:K⊆U)
    (su:ContDiffOn ℝ ∞ v U) (se:∀ᶠ j in l,ContDiffOn ℝ ∞ (u j) U)
    (conv:TendstoUniformlyOn (fun j=>jet2 (u j)) (jet2 v) l K):
    TendstoUniformlyOn (fun j=>jet2 (φ ∘ u j)) (jet2 (φ ∘ v)) l K:=by
  have cv:ContinuousOn (jet2 v) K:=(smoothOn_planar_two_jet op su).continuousOn.mono sub
  have cc:=compact_uniform_postcomposition_at_limit_jets l kc conv cv (planarJet2Prolongation φ)
    (fun x _=>(planarJet2Prolongation_smooth sf).continuous.continuousAt)
  intro r hr
  filter_upwards [cc r hr,se] with j near sj x hx
  rw [jet2_composition_is_prolonged_field sf op su (sub hx),jet2_composition_is_prolonged_field sf op sj (sub hx)]
  exact near x hx

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_uniform_postcomposition_of_two_jets
