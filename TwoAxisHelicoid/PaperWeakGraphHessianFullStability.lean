import TwoAxisHelicoid.PaperNormalGraphNormInstances
import TwoAxisHelicoid.PaperGraphHessianPicone
import Mathlib.Analysis.Normed.Operator.NormedSpace

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped NormalGraphNorms
open Set Function Complex Filter Metric Topology MeasureTheory
open scoped Topology ContDiff

abbrev GraphHeightJetSpace:=ℝ×(ℂ→L[ℝ]ℝ)
abbrev GraphHeightHessian := GraphHeightJetSpace →L[ℝ] (GraphHeightJetSpace →L[ℝ] ℝ)

theorem graphHeightJet_zero_off_support (φ:ℂ→ℝ) {z:ℂ} (off:z∉tsupport φ) :
    graphHeightJet φ z=0 := by
  apply Prod.ext
  · change φ z=0
    exact image_eq_zero_of_notMem_tsupport off
  · change fderiv ℝ φ z=0
    exact fderiv_of_notMem_tsupport ℝ off

theorem graphHeightJet_continuousAt {φ:ℂ→ℝ} {z:ℂ} (s:ContDiffAt ℝ ∞ φ z) :
    ContinuousAt (graphHeightJet φ) z :=
  s.continuousAt.prodMk (s.continuousAt_fderiv (by simp))

theorem graph_hessian_compact_integrable {U:Set ℂ} (op:IsOpen U)
    {H:ℂ→GraphHeightHessian} (hc:ContinuousOn H U) {w φ:ℂ→ℝ} (sw:ContDiffOn ℝ ∞ w U)
    (sφ:ContDiff ℝ ∞ φ) (cφ:HasCompactSupport φ) (sub:tsupport φ⊆U) :
    Integrable (fun z=>H z (graphHeightJet w z) (graphHeightJet φ z)) := by
  have off (z:ℂ) (hz:z∉tsupport φ):H z (graphHeightJet w z) (graphHeightJet φ z)=0:=by
    rw [graphHeightJet_zero_off_support φ hz,map_zero]
  have cont:Continuous (fun z=>H z (graphHeightJet w z) (graphHeightJet φ z)):=by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases inside:z∈tsupport φ
    · have neigh:=op.mem_nhds (sub inside)
      exact ((hc.continuousAt neigh).clm_apply (graphHeightJet_continuousAt (sw.contDiffAt neigh))).clm_apply
        (graphHeightJet_continuousAt sφ.contDiffAt)
    · exact continuousAt_const.congr_of_eventuallyEq (mem_of_superset
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds inside) (fun v hv=>off v hv))
  exact cont.integrable_of_hasCompactSupport (HasCompactSupport.intro cφ off)

/-- A positive weak solution of the complete linearized graph equation
makes the actual quadratic form nonnegative on every smooth compact test.
The Hessian may contain mixed value/slope terms of either sign. -/
theorem positive_weak_graph_hessian_full_stability {U:Set ℂ} (op:IsOpen U)
    {H:ℂ→GraphHeightHessian} (hc:ContinuousOn H U)
    (sym:∀ z∈U,∀ a b,H z a b=H z b a)
    (pos:∀ z∈U,∀ v:ℂ→L[ℝ]ℝ,0≤H z (0,v) (0,v))
    {w:ℂ→ℝ} (sw:ContDiffOn ℝ ∞ w U) (pw:∀ z∈U,0<w z)
    (weak:∀ ψ:ℂ→ℝ,ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ⊆U →
      ∫ z,H z (graphHeightJet w z) (graphHeightJet ψ z)=0)
    {φ:ℂ→ℝ} (sf:ContDiff ℝ ∞ φ) (cf:HasCompactSupport φ) (sub:tsupport φ⊆U) :
    0≤∫ z,H z (graphHeightJet φ z) (graphHeightJet φ z) := by
  let ψ:=fun z:ℂ=>φ z^2/w z
  have off (z:ℂ) (hz:z∉tsupport φ):ψ z=0:=by simp [ψ,image_eq_zero_of_notMem_tsupport hz]
  have supp:tsupport ψ⊆tsupport φ:=by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro z hz
    by_contra outside
    exact hz (off z outside)
  have cψ:HasCompactSupport ψ:=HasCompactSupport.intro cf off
  have sψ:ContDiff ℝ ∞ ψ:=by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases inside:z∈tsupport φ
    · exact (sf.contDiffAt.pow 2).div (sw.contDiffAt (op.mem_nhds (sub inside))) (pw z (sub inside)).ne'
    · exact contDiffAt_const.congr_of_eventuallyEq
        (mem_of_superset ((isClosed_tsupport φ).isOpen_compl.mem_nhds inside) (fun t ht=>off t ht))
  rw [←weak ψ sψ cψ (supp.trans sub)]
  apply integral_mono (graph_hessian_compact_integrable op hc sw sψ cψ (supp.trans sub))
    (graph_hessian_compact_integrable op hc sf.contDiffOn sf cf sub)
  intro z
  change H z (graphHeightJet w z) (graphHeightJet ψ z) ≤ H z (graphHeightJet φ z) (graphHeightJet φ z)
  by_cases inside:z∈tsupport φ
  · have hz:=sub inside
    rw [show graphHeightJet ψ z=_ from graph_height_quotient_test_jet (sf.contDiffAt.differentiableAt (by simp))
      ((sw.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)) (pw z hz).ne']
    exact graph_hessian_picone_inequality (H z) (sym z hz) (pos z hz) (graphHeightJet φ z) (graphHeightJet w z) (pw z hz).ne'
  · simp [graphHeightJet_zero_off_support φ inside,graphHeightJet_zero_off_support ψ (fun h=>inside (supp h))]

end TwoAxisHelicoid.Paper
