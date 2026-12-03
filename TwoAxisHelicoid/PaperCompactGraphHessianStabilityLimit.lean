import TwoAxisHelicoid.PaperNormalGraphNormInstances
import TwoAxisHelicoid.PaperWeakGraphHessianFullStability
import TwoAxisHelicoid.PaperNormalAreaSlopeEllipticity

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped NormalGraphNorms
open Set Function Complex Filter Metric Topology MeasureTheory
open scoped Topology ContDiff

theorem integrable_graph_jet_square {φ:ℂ→ℝ} (s:ContDiff ℝ ∞ φ) (c:HasCompactSupport φ) :
    Integrable (fun z=>‖graphHeightJet φ z‖^2) := by
  have co:Continuous (graphHeightJet φ):=continuous_iff_continuousAt.mpr (fun _=>graphHeightJet_continuousAt s.contDiffAt)
  apply (co.norm.pow 2).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro c
  intro z hz
  simp [graphHeightJet_zero_off_support φ hz]

/-- Nonnegativity passes to the Jacobi form on one actual compact test.
The Hessian convergence is required only on its support. -/
theorem compact_graph_hessian_stability_limit {U:Set ℂ} (op:IsOpen U)
    (K:ℂ→GraphHeightHessian) (ck:ContinuousOn K U)
    {φ:ℂ→ℝ} (s:ContDiff ℝ ∞ φ) (c:HasCompactSupport φ) (sub:tsupport φ⊆U)
    (approx:∀ ε:ℝ,0<ε → ∃ H:ℂ→GraphHeightHessian, ContinuousOn H U ∧
      (∀ z∈tsupport φ,‖H z-K z‖≤ε) ∧ 0≤∫ z,H z (graphHeightJet φ z) (graphHeightJet φ z)) :
    0≤∫ z,K z (graphHeightJet φ z) (graphHeightJet φ z) := by
  let Q:=fun (B:ℂ→GraphHeightHessian) (z:ℂ)=>B z (graphHeightJet φ z) (graphHeightJet φ z)
  let M:=∫ z,‖graphHeightJet φ z‖^2
  have qi (B:ℂ→GraphHeightHessian) (bc:ContinuousOn B U):Integrable (Q B):=
    graph_hessian_compact_integrable op bc s.contDiffOn s c sub
  have bound (ε:ℝ) (ep:0<ε) : 0 ≤ (∫ z,Q K z)+ε*M := by
    obtain ⟨H,hc,near,stable⟩:=approx ε ep
    have ri:=integrable_graph_jet_square s c
    have rhs:Integrable (fun z=>Q K z+ε*‖graphHeightJet φ z‖^2):=(qi K ck).add (ri.const_mul ε)
    have point (z:ℂ):Q H z≤Q K z+ε*‖graphHeightJet φ z‖^2:=by
      by_cases inside:z∈tsupport φ
      · have h:=(abs_le.mp (graph_hessian_op_error (H z) (K z) (graphHeightJet φ z))).2
        exact sub_le_iff_le_add'.mp (h.trans (mul_le_mul_of_nonneg_right (near z inside) (sq_nonneg _)))
      · simp [Q,graphHeightJet_zero_off_support φ inside]
    have integral:=integral_mono (qi H hc) rhs point
    have right: (∫ z,Q K z+ε*‖graphHeightJet φ z‖^2)=(∫ z,Q K z)+ε*M:=by
      rw [integral_add (qi K ck) (ri.const_mul ε),integral_const_mul]
    exact stable.trans (integral.trans_eq right)
  have eventual:∀ᶠ ε:ℝ in 𝓝[>] 0,0≤(∫ z,Q K z)+ε*M:=
    mem_of_superset self_mem_nhdsWithin bound
  have cv:Tendsto (fun ε:ℝ=>(∫ z,Q K z)+ε*M) (𝓝[>] 0) (𝓝 ((∫ z,Q K z)+0*M)):=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.continuousWithinAt
  simpa using ge_of_tendsto cv eventual

end TwoAxisHelicoid.Paper
