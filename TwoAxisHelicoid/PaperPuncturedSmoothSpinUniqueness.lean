import TwoAxisHelicoid.PaperPuncturedSpinRestriction
import TwoAxisHelicoid.PaperSpinSmoothTransport

/-! Uniqueness of smooth compact spin extensions, preserving the original
smooth bundle atlases and the literal cotangent-square maps. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E F : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [∀ b,Module ℝ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F]
  [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
  (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
  (ν : Bundle.TotalSpace ℂ F → TorusCotangentTotal L)

/-- Removing one point from the actual compact torus cannot make two
nonisomorphic compact quadratic complex lines become isomorphic. This
uses only the ordinary continuous spin-line axioms, and the given actual
punctured isomorphism; the compact models are constructed in the proof. -/
theorem actual_compact_smooth_spin_restriction_injective
    (hμ : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ μ)
    (hν : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ ν)
    (hμbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
    (hνbase : ∀ v : Bundle.TotalSpace ℂ F,(ν v).1=v.1)
    (hμhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
    (hνhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : F b),
      (show ℂ →L[ℂ] ℂ from (ν ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (ν ⟨b,v⟩).2))
    (hμsurj : Function.Surjective μ) (hνsurj : Function.Surjective ν)
    (K : PuncturedActualSpinLine L E ≃ₜ PuncturedActualSpinLine L F)
    (hK : ∀ v,ν (K v).1=μ v.1) :
    ∃ J : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ b,∃ j : E b ≃ₗ[ℂ] F b,∀ v,J ⟨b,v⟩=⟨b,j v⟩) ∧
      (∀ v,ν (J v)=μ v) ∧
      ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ J ∧
      ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ J.symm := by
  obtain ⟨J,hJ,hμJ⟩ := actual_compact_spin_restriction_injective L E F μ ν
    hμ.continuous hν.continuous hμbase hνbase hμhom hνhom hμsurj hνsurj K hK
  let P := torusSpinSquareCoefficient L E μ
  let Q := torusSpinSquareCoefficient L F ν
  have hP := torusSpinSquareCoefficient_smooth L E μ hμ
  have hQ := torusSpinSquareCoefficient_smooth L F ν hν
  have hPh := torusSpinSquareCoefficient_homogeneous L E μ hμhom
  have hQh := torusSpinSquareCoefficient_homogeneous L F ν hνhom
  have hPs := torusSpinSquareCoefficient_fiber_surjective L E μ hμbase hμsurj
  have hQs := torusSpinSquareCoefficient_fiber_surjective L F ν hνbase hνsurj
  have hPQ : ∀ v,Q (J v)=P v := by
    intro v
    exact congrArg (fun x : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from x.2) 1) (hμJ v)
  exact ⟨J,hJ,hμJ,
    quadraticLineEquiv_contMDiff 𝓘(ℝ,ℂ) E F P Q hP hQ hPh hQh hPs hQs J hJ hPQ,
    quadraticLineEquiv_symm_contMDiff 𝓘(ℝ,ℂ) E F P Q hP hQ hPh hQh hPs hQs J hJ hPQ⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_compact_smooth_spin_restriction_injective
