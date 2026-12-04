import Mathlib.Analysis.Complex.Conformal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Function
open scoped Topology
/-- A real primitive of the rotated real differential is the actual
imaginary part of a holomorphic function in this oriented chart. -/
theorem physical_conjugate_pair_differentiableAt {u v : ℂ → ℝ} {p : ℂ} {A B : ℂ →L[ℝ] ℝ}
    (hu : HasFDerivAt u A p) (hv : HasFDerivAt v B p)
    (cr : ∀ t : ℂ, B t = - A (I*t)) :
    DifferentiableAt ℂ (fun z => (u z : ℂ) + I * (v z : ℂ)) p := by
  let X : ℝ →L[ℝ] ℂ := ofRealCLM
  let Y : ℝ →L[ℝ] ℂ := I • ofRealCLM
  have D := (X.hasFDerivAt.comp p hu).add (Y.hasFDerivAt.comp p hv)
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨D.differentiableAt,?_⟩
  change fderiv ℝ ((X ∘ u)+(Y ∘ v)) p I = I • fderiv ℝ ((X ∘ u)+(Y ∘ v)) p 1
  rw [D.fderiv]
  change (A I : ℂ) + I * (B I : ℂ) = I * ((A 1 : ℂ) + I * (B 1 : ℂ))
  rw [cr,cr,I_mul_I,mul_one,map_neg,neg_neg,Complex.ofReal_neg]
  calc
    _ = (A I : ℂ) + I*(A 1 : ℂ) := rfl
    _ = _ := by rw [mul_add,←mul_assoc,I_mul_I]; ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_conjugate_pair_differentiableAt
