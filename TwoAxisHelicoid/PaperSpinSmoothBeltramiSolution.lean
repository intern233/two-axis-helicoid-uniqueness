import TwoAxisHelicoid.PaperSpinBeltramiStaticConductivity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology DifferentialGeometry.Analysis
open scoped ContDiff

theorem spinSmoothBeltramiSolution {Ω : Set ℂ} (hΩ : IsOpen Ω) {m f : ℂ → ℂ}
    (hm : ContDiffOn ℝ ∞ m Ω) (hn : ∀ z∈Ω, ‖m z‖<1)
    (hf : DifferentiableOn ℝ f Ω)
    (heq : ∀ z∈Ω, complexAntilinearPart (fderiv ℝ f z) = m z * complexLinearPart (fderiv ℝ f z)) :
    ContDiffOn ℝ ∞ f Ω := by
  intro z hz
  obtain ⟨e,hep,heΩ,_,he,_,hdet,hB⟩ := exists_local_isothermal_coordinates hΩ (fun z=>spinStaticConductivity (m z))
    (spinStaticConductivity_smooth hm hn) (fun z h=>spinStaticConductivity_positive (hn z h))
    (fun z h=>spinStaticConductivity_det (hn z h)) hz
  have ha := analyticOnNhd_comp_symm_of_same_beltrami hf heq e heΩ (he.differentiableOn (by simp))
    (fun w hw => (hdet w hw).ne') (fun w hw => by simpa only [spinStaticConductivity_beltrami (hn w (heΩ hw))] using hB w hw)
  have hc := (ha (e z) (e.map_source hep)).contDiffAt (n:=∞) |>.restrict_scalars ℝ
  have hcomp := hc.comp z (he.contDiffAt (e.open_source.mem_nhds hep))
  apply ContDiffAt.contDiffWithinAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hep] with v hv
  simp [Function.comp_apply,e.left_inv hv]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSmoothBeltramiSolution
