import TwoAxisHelicoid.PaperRawEndPhysicalCompanionCommonNormal
import TwoAxisHelicoid.UniformTangentGraphComplex
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Function Topology Metric
open scoped Manifold ContDiff

/-- The original end conjugate differential commutes with arbitrary nonzero
spatial scaling and arbitrary real differentiable parametrizations. -/
theorem raw_rescaled_end_conjugate_derivative
    {M : Type} (X Y N : M → Fin 3 → ℝ) (K : Set M)
    (companion : ∀ (p : ℂ → M) (z : ℂ), p z ∉ K → DifferentiableAt ℝ (X ∘ p) z →
      DifferentiableAt ℝ (Y ∘ p) z ∧ ∀ v : ℂ,
        fderiv ℝ (Y ∘ p) z v = -(N (p z) ⨯₃ fderiv ℝ (X ∘ p) z v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) z v)‖ = ‖coordinateToEuclidean (fderiv ℝ (X ∘ p) z v)‖)
    {a : ℝ} (nz : a ≠ 0) (p : ℂ → M) {z : ℂ} (endPoint : p z ∉ K)
    (d : DifferentiableAt ℝ (fun w => a • X (p w)) z) :
    let F := fun w => a • X (p w)
    let G := fun w => a • Y (p w)
    DifferentiableAt ℝ G z ∧ ∀ v : ℂ,
      fderiv ℝ G z v = -(N (p z) ⨯₃ fderiv ℝ F z v) ∧
      ‖coordinateToEuclidean (fderiv ℝ G z v)‖ = ‖coordinateToEuclidean (fderiv ℝ F z v)‖ := by
  have dp : DifferentiableAt ℝ (X ∘ p) z := by
    simpa [Function.comp_def,smul_smul,nz] using d.const_smul a⁻¹
  obtain ⟨dy,form⟩ := companion p z endPoint dp
  refine ⟨dy.const_smul a,?_⟩
  intro v
  have yf := (dy.hasFDerivAt.const_smul a).fderiv
  have xf := (dp.hasFDerivAt.const_smul a).fderiv
  change fderiv ℝ (fun w => a • Y (p w)) z = _ at yf
  change fderiv ℝ (fun w => a • X (p w)) z = _ at xf
  rw [yf,xf]
  simp only [_root_.smul_apply,map_smul,norm_smul]
  refine ⟨?_,(congrArg (fun t : ℝ => ‖a‖ * t) (form v).2)⟩
  simpa only [smul_neg] using congrArg (fun u => a • u) (form v).1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_rescaled_end_conjugate_derivative

