import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The ordinary pullback line bundle and its literal cotangent-valued
square map along an arbitrary biholomorphism. The inverse differential,
quadratic homogeneity and fiberwise surjectivity are proved here. Regularity
of the resulting cotangent total-space map is a separate theorem. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Bundle
open scoped Topology ContDiff Manifold Bundle
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
  (φ : Y ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Z)

 theorem biholomorphic_mfderiv_left_inverse (y : Y) :
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y)).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y)=
      ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ) y) := by
  have h:=mfderiv_comp y (φ.symm.mdifferentiable (by simp) (φ y))
    (φ.mdifferentiable (by simp) y)
  have he:φ.symm ∘ φ=(id:Y → Y):=funext φ.symm_apply_apply
  rw [he,mfderiv_id] at h
  exact h.symm

 theorem biholomorphic_mfderiv_right_inverse (y : Y) :
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y))=
      ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ) (φ y)) := by
  have h := biholomorphic_mfderiv_left_inverse φ.symm (φ y)
  change (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm (φ y)) : ℂ →L[ℂ] ℂ).comp
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y)) = ContinuousLinearMap.id ℂ ℂ at h
  change (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y : ℂ →L[ℂ] ℂ).comp
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y)) = ContinuousLinearMap.id ℂ ℂ
  erw [φ.symm_apply_apply y] at h
  exact h

variable (E : Z → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

abbrev BiholomorphicSpinPullbackFiber := φ.toContMDiffMap *ᵖ E

instance biholomorphicSpinPullback_holomorphic :
    ContMDiffVectorBundle ω ℂ (BiholomorphicSpinPullbackFiber φ E) 𝓘(ℂ) :=
  inferInstanceAs (ContMDiffVectorBundle ω ℂ (φ.toContMDiffMap *ᵖ E) 𝓘(ℂ))

variable (μ : ∀ z,E z → (TangentSpace 𝓘(ℂ) z →L[ℂ] ℂ))

def biholomorphicSpinPullbackSquare (y : Y) (v : BiholomorphicSpinPullbackFiber φ E y) :
    TangentSpace 𝓘(ℂ) y →L[ℂ] ℂ :=
  (μ (φ y) v).comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y)

 theorem biholomorphicSpinPullbackSquare_apply (y : Y)
    (v : BiholomorphicSpinPullbackFiber φ E y) (w : TangentSpace 𝓘(ℂ) y) :
    biholomorphicSpinPullbackSquare φ E μ y v w=
      μ (φ y) v (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y w) := rfl

 theorem biholomorphicSpinPullbackSquare_homogeneous
    (hom : ∀ z (a : ℂ) (v : E z),μ z (a • v)=a^2 • μ z v)
    (y : Y) (a : ℂ) (v : BiholomorphicSpinPullbackFiber φ E y) :
    biholomorphicSpinPullbackSquare φ E μ y (a • v)=
      a^2 • biholomorphicSpinPullbackSquare φ E μ y v := by
  change (μ (φ y) (a • (v : E (φ y)))).comp
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y) = a^2 • ((μ (φ y) v).comp
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y))
  erw [hom,ContinuousLinearMap.smul_comp]

 theorem biholomorphicSpinPullbackSquare_surjective
    (surj : ∀ z,Function.Surjective (μ z)) (y : Y) :
    Function.Surjective (biholomorphicSpinPullbackSquare φ E μ y) := by
  intro η
  obtain ⟨v,hv⟩:=surj (φ y) (η.comp (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ y)))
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

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.biholomorphicSpinPullbackSquare_surjective
