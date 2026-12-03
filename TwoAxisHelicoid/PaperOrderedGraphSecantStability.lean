import TwoAxisHelicoid.PaperNormalGraphNormInstances
import TwoAxisHelicoid.PaperWeakGraphHessianFullStability
import TwoAxisHelicoid.PaperSecantGraphHessian

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped NormalGraphNorms
open Set Function Complex Filter Metric Topology MeasureTheory
open scoped Topology ContDiff Interval

theorem graphHeightJet_sub {u v:ℂ→ℝ} {z:ℂ} (dv:DifferentiableAt ℝ v z) (du:DifferentiableAt ℝ u z) :
    graphHeightJet (v-u) z=graphHeightJet v z-graphHeightJet u z := by
  apply Prod.ext
  · rfl
  · exact (dv.hasFDerivAt.sub du.hasFDerivAt).fderiv

theorem graph_covector_test_integrable {U:Set ℂ} (op:IsOpen U)
    {G:ℂ→GraphHeightJetSpace→L[ℝ]ℝ} (cg:ContinuousOn G U) {ψ:ℂ→ℝ}
    (ss:ContDiff ℝ ∞ ψ) (cp:HasCompactSupport ψ) (sub:tsupport ψ⊆U) :
    Integrable (fun z=>G z (graphHeightJet ψ z)) := by
  have off (z:ℂ) (o:z∉tsupport ψ):G z (graphHeightJet ψ z)=0:=by rw [graphHeightJet_zero_off_support ψ o,map_zero]
  have c:Continuous (fun z=>G z (graphHeightJet ψ z)):=by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases inside:z∈tsupport ψ
    · exact (cg.continuousAt (op.mem_nhds (sub inside))).clm_apply (graphHeightJet_continuousAt ss.contDiffAt)
    · exact continuousAt_const.congr_of_eventuallyEq (mem_of_superset ((isClosed_tsupport ψ).isOpen_compl.mem_nhds inside) (fun t ht=>off t ht))
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.intro cp off)

/-- Subtracting the two exact first variations gives the weak equation
for the positive separation in the averaged Hessian. -/
theorem exact_ordered_graph_secant_nonnegative {U:Set ℂ} (op:IsOpen U)
    (A:ℂ→GraphHeightJetSpace→ℝ) {u v:ℂ→ℝ} (su:ContDiffOn ℝ ∞ u U) (sv:ContDiffOn ℝ ∞ v U)
    (ord:∀ z∈U,u z<v z)
    (smooth:∀ z∈U,∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ ∞ (A z) (graphJetSegment (graphHeightJet u z) (graphHeightJet v z) t))
    (cu:ContinuousOn (fun z=>fderiv ℝ (A z) (graphHeightJet u z)) U)
    (cv:ContinuousOn (fun z=>fderiv ℝ (A z) (graphHeightJet v z)) U)
    (ch:ContinuousOn (fun z=>secantGraphHessian (A z) (graphHeightJet u z) (graphHeightJet v z)) U)
    (sl:∀ z∈U,∀ a:ℂ→L[ℝ]ℝ, 0 ≤ secantGraphHessian (A z) (graphHeightJet u z) (graphHeightJet v z) (0,a) (0,a))
    (zero:∀ w∈({u,v}:Set (ℂ→ℝ)),∀ ψ:ℂ→ℝ,ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ⊆U →
      ∫ z,fderiv ℝ (A z) (graphHeightJet w z) (graphHeightJet ψ z)=0)
    {φ:ℂ→ℝ} (sφ:ContDiff ℝ ∞ φ) (cφ:HasCompactSupport φ) (sub:tsupport φ⊆U) :
    0 ≤ ∫ z,secantGraphHessian (A z) (graphHeightJet u z) (graphHeightJet v z) (graphHeightJet φ z) (graphHeightJet φ z) := by
  let H:=fun z=>secantGraphHessian (A z) (graphHeightJet u z) (graphHeightJet v z)
  apply positive_weak_graph_hessian_full_stability op (H:=H) ch (fun z hz=>secant_graph_hessian_symmetric (smooth z hz)) sl
    (w:=v-u) (sv.sub su) (fun z hz=>sub_pos.mpr (ord z hz)) _ sφ cφ sub
  intro ψ ss cp support
  have eq (z:ℂ):H z (graphHeightJet (v-u) z) (graphHeightJet ψ z)=
      fderiv ℝ (A z) (graphHeightJet v z) (graphHeightJet ψ z)-fderiv ℝ (A z) (graphHeightJet u z) (graphHeightJet ψ z) := by
    by_cases inside:z∈tsupport ψ
    · have nh:=op.mem_nhds (support inside)
      rw [graphHeightJet_sub ((sv.contDiffAt nh).differentiableAt (by simp)) ((su.contDiffAt nh).differentiableAt (by simp))]
      exact DFunLike.congr_fun (secant_graph_first_variation (smooth z (support inside))) (graphHeightJet ψ z)
    · simp [graphHeightJet_zero_off_support ψ inside]
  simp_rw [eq]
  rw [integral_sub (graph_covector_test_integrable op cv ss cp support) (graph_covector_test_integrable op cu ss cp support),
    zero v (by simp) ψ ss cp support,zero u (by simp) ψ ss cp support,sub_zero]

end TwoAxisHelicoid.Paper
