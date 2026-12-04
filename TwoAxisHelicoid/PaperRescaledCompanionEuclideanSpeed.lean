import TwoAxisHelicoid.PaperRescaledEndConjugateDerivative
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Function Topology Metric
open scoped Manifold ContDiff

theorem raw_rescaled_euclidean_companion_speed
    {M : Type} (X Y N : M → Fin 3 → ℝ) (K : Set M)
    (companion : ∀ (p : ℂ → M) (z : ℂ), p z ∉ K → DifferentiableAt ℝ (X ∘ p) z →
      DifferentiableAt ℝ (Y ∘ p) z ∧ ∀ v : ℂ,
        fderiv ℝ (Y ∘ p) z v = -(N (p z) ⨯₃ fderiv ℝ (X ∘ p) z v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) z v)‖ = ‖coordinateToEuclidean (fderiv ℝ (X ∘ p) z v)‖)
    {a : ℝ} (nz : a ≠ 0) (p : ℂ → M) {z : ℂ} (endPoint : p z ∉ K)
    (d : DifferentiableAt ℝ (coordinateToEuclidean ∘ fun w => a • X (p w)) z) :
    let F := coordinateToEuclidean ∘ fun w => a • X (p w)
    let G := coordinateToEuclidean ∘ fun w => a • Y (p w)
    DifferentiableAt ℝ G z ∧ ∀ v : ℂ, ‖fderiv ℝ G z v‖ = ‖fderiv ℝ F z v‖ := by
  let F := fun w => a • X (p w)
  let G := fun w => a • Y (p w)
  have cx : DifferentiableAt ℝ F z := surfaceCartesianEquiv.differentiableAt.comp z d
  obtain ⟨cy,law⟩ := raw_rescaled_end_conjugate_derivative X Y N K companion nz p endPoint cx
  refine ⟨coordinateToEuclidean.differentiableAt.comp z cy,?_⟩
  intro v
  change ‖fderiv ℝ (coordinateToEuclidean ∘ G) z v‖ = ‖fderiv ℝ (coordinateToEuclidean ∘ F) z v‖
  rw [fderiv_comp z coordinateToEuclidean.differentiableAt cy,fderiv_comp z coordinateToEuclidean.differentiableAt cx]
  simpa only [coordinateToEuclidean.fderiv,ContinuousLinearMap.comp_apply] using (law v).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_rescaled_euclidean_companion_speed
