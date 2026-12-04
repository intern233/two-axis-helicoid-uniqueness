import TwoAxisHelicoid.PaperFinitePunctureLogStability
import TwoAxisHelicoid.TwoAxisZeroCapacityStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology MeasureTheory
open scoped Topology ContDiff

/-- Removing finitely many points leaves smooth compact Jacobi stability
unchanged on any plane open set for a locally continuous potential. -/
theorem plane_jacobi_stability_fill_finset (F:Finset ℂ) {U:Set ℂ} (op:IsOpen U) (P:ℂ→ℝ) (cP:ContinuousOn P U)
    (stable:∀ψ:ℂ→ℝ,ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ⊆U \ (↑F:Set ℂ) →
      0≤∫ z,planeGradientSq ψ z-P z*ψ z^2) :
    ∀φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U →
      0≤∫ z,planeGradientSq φ z-P z*φ z^2 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro φ sf cf sub
    exact stable φ sf cf (by simpa using sub)
  | @insert a F fresh ih =>
    apply ih
    intro ψ sf cf sub
    let V:=U \ (↑F:Set ℂ)
    have ov:IsOpen V:=op.sdiff F.finite_toSet.isClosed
    by_cases inside:a∈V
    · apply zero_capacity_punctured_stability_plane ov inside (cP.mono sdiff_subset) _ sf cf sub
      intro h sh ch supp
      apply stable h sh ch
      intro z hz
      obtain ⟨⟨zu,off⟩,ne⟩:=supp hz
      exact ⟨zu,by simpa [Finset.mem_insert,not_or] using And.intro (fun same:z=a=>ne same) off⟩
    · apply stable ψ sf cf
      intro z hz
      obtain ⟨zu,off⟩:=sub hz
      have ne:z≠a:=fun e=>inside (e ▸ sub hz)
      exact ⟨zu,by simpa [Finset.mem_insert,not_or] using And.intro ne off⟩

/-- Arbitrarily many isolated marked points in a compact test window can be
filled after testing the actual simultaneous-logarithm cover of their complement. -/
theorem filled_stability_of_finite_log_tests (F:Finset ℂ) {U:Set ℂ} (op:IsOpen U) (P:ℂ→ℝ)
    (cP:ContinuousOn P U)
    (stable:∀ψ:ℂ→ℝ,ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ⊆U \ (↑F:Set ℂ) →
      ∀ (n:ℕ) [NeZero n],0≤∫ z,logCoverJacobiTrace (fun i:F=>i.1) n P ψ z) :
    ∀φ:ℂ→ℝ,ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U →
      0≤∫ z,planeGradientSq φ z-P z*φ z^2 := by
  apply plane_jacobi_stability_fill_finset F op P cP
  intro ψ smooth compact supp
  apply finite_puncture_log_stability_descent (fun i:F=>i.1) op P ψ cP smooth compact
    (fun _ hz=>(supp hz).1) _ (stable ψ smooth compact supp)
  intro z hz i eq
  exact (supp hz).2 (eq ▸ i.2)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.plane_jacobi_stability_fill_finset
#print axioms TwoAxisHelicoid.Paper.filled_stability_of_finite_log_tests
