import TwoAxisHelicoid.PaperBiholomorphicSpinPullbackRegularity

/-! Actual holomorphic sections and the cotangent-valued two-spinor formula
are functorial under biholomorphic pullback, with the actual differential. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
  (φ : Y ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Z)
variable (E : Z → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

instance biholomorphicSpinPullback_addCommGroup :
    ∀ y,AddCommGroup (BiholomorphicSpinPullbackFiber φ E y) :=
  fun y => inferInstanceAs (AddCommGroup (E (φ y)))

theorem biholomorphicSpinPullback_section_holomorphic (S : ∀ z,E z)
    (hS : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun z => (⟨z,S z⟩ : Bundle.TotalSpace ℂ E))) :
    ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun y => (⟨y,S (φ y)⟩ : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E))) := by
  intro y
  have h := (Bundle.contMDiffAt_totalSpace.mp ((hS.comp φ.contMDiff).contMDiffAt (x:=y))).2
  exact Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id,h⟩

theorem biholomorphicSpinPullback_pair_formula
    (μ : ∀ z,E z → SurfaceCanonicalFiber z) (S : Fin 2 → ∀ z,E z) (y : Y) (j : Fin 3) :
    cotangentPairForm (BiholomorphicSpinPullbackFiber φ E)
      (biholomorphicSpinPullbackSquare φ E μ) y (fun i => S i (φ y)) j =
      (cotangentPairForm E μ (φ y) (fun i => S i (φ y)) j).comp
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y) := by
  fin_cases j <;> rfl

theorem biholomorphic_covector_pullback_injective (y : Y) :
    Function.Injective (fun f : SurfaceCanonicalFiber (φ y) =>
      f.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y)) := by
  intro f g h
  apply ContinuousLinearMap.ext
  intro z
  have he := congrArg (fun F : ℂ →L[ℂ] ℂ => F (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y) z)) h
  have hi := congrArg (fun F : ℂ →L[ℂ] ℂ => F z) (biholomorphic_mfderiv_right_inverse φ y)
  change f (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y) z))=
    g (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y) z)) at he
  change mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y) z)=z at hi
  erw [hi] at he
  exact he

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.biholomorphicSpinPullback_pair_formula
