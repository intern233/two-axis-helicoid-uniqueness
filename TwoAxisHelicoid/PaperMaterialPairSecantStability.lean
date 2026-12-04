import TwoAxisHelicoid.PaperOrderedGraphSecantStability
import TwoAxisHelicoid.PaperMaterialLocalizedStability
import TwoAxisHelicoid.PaperMaterialSeparationFlux

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped NormalGraphNorms
open Set Function Complex Filter Metric Topology MeasureTheory
open scoped Topology ContDiff Interval

theorem original_pair_localized_secant_stability {U:Set ℂ} (op:IsOpen U)
    (A:ℂ→GraphHeightJetSpace→ℝ) {u v:ℂ→ℝ} (su:ContDiffOn ℝ ∞ u U) (sv:ContDiffOn ℝ ∞ v U)
    (ord:∀ z∈U,u z<v z)
    (smooth:∀ z∈U,∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ (A z) (graphJetSegment (graphHeightJet u z) (graphHeightJet v z) t))
    (cu:ContinuousOn (fun z=>fderiv ℝ (A z) (graphHeightJet u z)) U)
    (cv:ContinuousOn (fun z=>fderiv ℝ (A z) (graphHeightJet v z)) U)
    (ch:ContinuousOn (fun z=>secantGraphHessian (A z) (graphHeightJet u z) (graphHeightJet v z)) U)
    (sl:∀ z∈U,∀ a:ℂ→L[ℝ]ℝ, 0 ≤ secantGraphHessian (A z) (graphHeightJet u z) (graphHeightJet v z) (0,a) (0,a))
    (zero:∀ w∈({u,v}:Set (ℂ→ℝ)),∀ ψ:ℂ→ℝ,ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ⊆U →
      ∫ z,fderiv ℝ (A z) (graphHeightJet w z) (graphHeightJet ψ z)=0)
    {χ φ:ℂ→ℝ} (sc:ContDiff ℝ ∞ χ) (cc:HasCompactSupport χ) (sub:tsupport χ⊆U)
    (nonneg:∀ z,0≤χ z) (sf:ContDiff ℝ ∞ φ) :
    let H:=fun z=>secantGraphHessian (A z) (graphHeightJet u z) (graphHeightJet v z)
    let Q:=fun z=>χ z*H z (graphHeightJet φ z) (graphHeightJet φ z)
    let B:=fun z=>separationFlux (A z) u v z (φ z) (fderiv ℝ χ z)
    Integrable Q ∧ Integrable B ∧ 0≤(∫ z,Q z)+(∫ z,B z) := by
  intro H Q B
  apply material_localized_stability_with_correction op ch (fun z hz=>secant_graph_hessian_symmetric (smooth z hz))
    sl (sv.sub su) (fun z hz=>sub_pos.mpr (ord z hz)) _ sc cc sub nonneg sf
  intro ψ ss cp support
  have eq (z:ℂ):H z (graphHeightJet (v-u) z) (graphHeightJet ψ z)=
      fderiv ℝ (A z) (graphHeightJet v z) (graphHeightJet ψ z)-fderiv ℝ (A z) (graphHeightJet u z) (graphHeightJet ψ z) := by
    by_cases inside:z∈tsupport ψ
    · have nh:=op.mem_nhds (support inside)
      rw [graphHeightJet_sub ((sv.contDiffAt nh).differentiableAt (by simp)) ((su.contDiffAt nh).differentiableAt (by simp))]
      exact DFunLike.congr_fun (secant_graph_first_variation (smooth z (support inside))) (graphHeightJet ψ z)
    · simp [graphHeightJet_zero_off_support ψ inside]
  change (∫ z,H z (graphHeightJet (v-u) z) (graphHeightJet ψ z))=0
  simp_rw [eq]
  rw [integral_sub (graph_covector_test_integrable op cv ss cp support) (graph_covector_test_integrable op cu ss cp support),
    zero v (by simp) ψ ss cp support,zero u (by simp) ψ ss cp support,sub_zero]

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.original_pair_localized_secant_stability
