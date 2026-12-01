import TwoAxisHelicoid.PaperBiholomorphicSpinPullback
import TwoAxisHelicoid.PaperSurfacePartialDifferential
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Naturality of the actual (1,0) differential, deriving the real/complex
manifold-derivative comparison from the same given charts. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]

theorem complex_manifold_hasMFDeriv_real {f : Y → Z} {y : Y}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f y
      ((mfderiv 𝓘(ℂ) 𝓘(ℂ) f y).restrictScalars ℝ) := by
  refine ⟨hf.continuousAt,?_⟩
  convert hf.hasMFDerivAt.2.restrictScalars ℝ using 1 <;> rfl

theorem complex_manifold_mfderiv_real {f : Y → Z} {y : Y}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f y=
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) f y).restrictScalars ℝ :=
  (complex_manifold_hasMFDeriv_real hf).mfderiv

theorem surfacePartialX_holomorphic_pullback (φ : Y → Z) (X : Z → Fin 3 → ℝ) (y : Y)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hX : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X (φ y)) (j : Fin 3) :
    surfacePartialX (X ∘ φ) y j=(surfacePartialX X (φ y) j).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y) := by
  have hfr := (complex_manifold_hasMFDeriv_real hf).mdifferentiableAt
  have hd := mfderiv_comp y hX hfr
  apply ContinuousLinearMap.ext
  intro v
  change surfacePartialX (X ∘ φ) y j v=
    surfacePartialX X (φ y) j (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y v)
  erw [surfacePartialX_apply,surfacePartialX_apply]
  erw [hd,complex_manifold_mfderiv_real hf]
  change ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X (φ y)
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y v) j:ℂ)-I*
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X (φ y)
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y (I*(show ℂ from v))) j:ℂ))/2 = _
  have hi := (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y).map_smul I v
  erw [hi]
  rfl

variable [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
  (φ : Y ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Z)

theorem surfacePartialX_biholomorphic_pullback (X : Z → Fin 3 → ℝ) (y : Y)
    (hX : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X (φ y)) (j : Fin 3) :
    surfacePartialX (X ∘ φ) y j=(surfacePartialX X (φ y) j).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y) :=
  surfacePartialX_holomorphic_pullback φ X y (φ.mdifferentiable (by simp) y) hX j

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surfacePartialX_biholomorphic_pullback
