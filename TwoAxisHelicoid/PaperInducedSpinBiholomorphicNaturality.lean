import TwoAxisHelicoid.PaperSmoothBiholomorphicSpinPullback
import TwoAxisHelicoid.PaperBiholomorphicPartialDifferential
import TwoAxisHelicoid.PaperCotangentSpinLiftSmoothUniqueness

/-! Genuine smooth functoriality of the cotangent spin lift under a
biholomorphic change of the actual source surface. The cotangent map uses
its actual manifold differential, and neither given line atlas is changed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
  (φ : Y ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Z)
variable (E : Z → Type*) (F : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [∀ b,Module ℝ (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]

/-- Actual induced cotangent spin lines are naturally isomorphic after
biholomorphic reparametrization, whenever their defining spinor lifts are
provided. There is no holomorphic-atlas assumption on the two spin lines. -/
theorem induced_spin_biholomorphic_naturality
    (X : Z → Fin 3 → ℝ) (hX : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X)
    (μ : ∀ z,E z → SurfaceCanonicalFiber z) (ν : ∀ y,F y → SurfaceCanonicalFiber y)
    (hμhom : ∀ z (a : ℂ) (v : E z),μ z (a • v)=a^2 • μ z v)
    (hμsurj : ∀ z,Function.Surjective (μ z))
    (hνhom : ∀ y (a : ℂ) (v : F y),ν y (a • v)=a^2 • ν y v)
    (S : Fin 2 → ∀ z,E z) (T : Fin 2 → ∀ y,F y)
    (hS : ∀ i,ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun z => (⟨z,S i z⟩ : Bundle.TotalSpace ℂ E)))
    (hT : ∀ i,ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun y => (⟨y,T i y⟩ : Bundle.TotalSpace ℂ F)))
    (hn : ∀ z,(fun j => surfacePartialX X z j)≠0)
    (he : ∀ z,cotangentPairForm E μ z (fun i => S i z)=(fun j => surfacePartialX X z j))
    (hf : ∀ y,cotangentPairForm F ν y (fun i => T i y)=(fun j => surfacePartialX (X ∘ φ) y j)) :
    ∃ K : Bundle.TotalSpace ℂ (BiholomorphicSpinPullbackFiber φ E) ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ y,∃ k : BiholomorphicSpinPullbackFiber φ E y ≃ₗ[ℂ] F y,
        (∀ v,K ⟨y,v⟩=⟨y,k v⟩) ∧ (∀ i,k (S i (φ y))=T i y) ∧
        ∀ v,ν y (k v)=biholomorphicSpinPullbackSquare φ E μ y v) ∧
      ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ K ∧
      ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ K.symm := by
  have hp (y : Y) (j : Fin 3) :
      cotangentPairForm (BiholomorphicSpinPullbackFiber φ E)
        (biholomorphicSpinPullbackSquare φ E μ) y (fun i => S i (φ y)) j =
        (surfacePartialX X (φ y) j).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y) := by
    have ha : cotangentPairForm (BiholomorphicSpinPullbackFiber φ E)
        (biholomorphicSpinPullbackSquare φ E μ) y (fun i => S i (φ y)) j =
        (cotangentPairForm E μ (φ y) (fun i => S i (φ y)) j).comp
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y) := by
      fin_cases j <;> rfl
    rw [ha,he]
  have hom (y : Y) (a : ℂ) (v : BiholomorphicSpinPullbackFiber φ E y) :
      biholomorphicSpinPullbackSquare φ E μ y (a • v)=
        a^2 • biholomorphicSpinPullbackSquare φ E μ y v := by
    change (μ (φ y) (a • (v : E (φ y)))).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y) = a^2 • ((μ (φ y) v).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y))
    erw [hμhom,ContinuousLinearMap.smul_comp]
  have surj (y : Y) : Function.Surjective (biholomorphicSpinPullbackSquare φ E μ y) := by
    intro η
    obtain ⟨v,hv⟩:=hμsurj (φ y) (η.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y)))
    refine ⟨v,?_⟩
    unfold biholomorphicSpinPullbackSquare
    rw [hv]
    change ((η : ℂ →L[ℂ] ℂ).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y))).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y) = η
    have hi := biholomorphic_mfderiv_left_inverse φ y
    change (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y) : ℂ →L[ℂ] ℂ).comp
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y) = ContinuousLinearMap.id ℂ ℂ at hi
    erw [ContinuousLinearMap.comp_assoc,hi]
    exact ContinuousLinearMap.comp_id η
  apply cotangent_spin_lift_smooth_isomorphism
    (BiholomorphicSpinPullbackFiber φ E) F (biholomorphicSpinPullbackSquare φ E μ) ν
    hom surj hνhom
    (fun i y => S i (φ y)) T
    (fun i => biholomorphicSpinPullback_section_smooth φ E (S i) (hS i)) hT
  · intro y hz
    apply hn (φ y)
    funext j
    have h := congrFun hz j
    rw [hp] at h
    apply biholomorphic_covector_pullback_injective φ y
    exact h
  · intro y
    funext j
    rw [hp,hf]
    exact (surfacePartialX_biholomorphic_pullback φ X y (hX (φ y)) j).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.induced_spin_biholomorphic_naturality
