import TwoAxisHelicoid.PaperPuncturedQuadraticLineClassification
import TwoAxisHelicoid.PaperPuncturedMultiplierHolomorphic
import TwoAxisHelicoid.PaperComplexVectorBundleReal

/-! Smooth and holomorphic compact model identifications for actual
punctured spin lines, retaining the given bundle atlas. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E : PuncturedPeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  (P : Bundle.TotalSpace ℂ E → ℂ)
  (hPhom : ∀ (b : PuncturedPeriodTorus L) (a : ℂ) (v : E b),P ⟨b,a • v⟩=a^2*P ⟨b,v⟩)
  (hPsurj : ∀ b,Function.Surjective (fun v : E b => P ⟨b,v⟩))

include hPhom hPsurj in
theorem punctured_holomorphic_quadratic_line_model_exists
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (hP : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω P) :
    ∃ χ : L.lattice →+ ZMod 2,
      ∃ G : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ) ≃ₜ Bundle.TotalSpace ℂ E,
        (∀ b,∃ g : PuncturedMultiplierFiber L χ b ≃ₗ[ℂ] E b,∀ v,G ⟨b,v⟩=⟨b,g v⟩) ∧
        (∀ v,P (G v)=puncturedMultiplierCoefficient L χ v) ∧
        ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G ∧
        ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G.symm := by
  obtain ⟨χ,G,hG,hPG⟩ := punctured_quadratic_line_model_exists L E P hP.continuous hPhom hPsurj
  refine ⟨χ,G,hG,hPG,?_,?_⟩
  · exact quadraticLineEquiv_holomorphic 𝓘(ℂ) (PuncturedMultiplierFiber L χ) E
      (puncturedMultiplierCoefficient L χ) P (puncturedMultiplierCoefficient_holomorphic L χ) hP
      (puncturedMultiplierCoefficient_homogeneous L χ) hPhom
      (puncturedMultiplierCoefficient_surjective L χ) hPsurj G hG hPG
  · exact quadraticLineEquiv_symm_holomorphic 𝓘(ℂ) (PuncturedMultiplierFiber L χ) E
      (puncturedMultiplierCoefficient L χ) P (puncturedMultiplierCoefficient_holomorphic L χ) hP
      (puncturedMultiplierCoefficient_homogeneous L χ) hPhom
      (puncturedMultiplierCoefficient_surjective L χ) hPsurj G hG hPG

include hPhom hPsurj in
theorem punctured_smooth_quadratic_line_model_exists
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (hP : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ P) :
    ∃ χ : L.lattice →+ ZMod 2,
      ∃ G : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ) ≃ₜ Bundle.TotalSpace ℂ E,
        (∀ b,∃ g : PuncturedMultiplierFiber L χ b ≃ₗ[ℂ] E b,∀ v,G ⟨b,v⟩=⟨b,g v⟩) ∧
        (∀ v,P (G v)=puncturedMultiplierCoefficient L χ v) ∧
        ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G ∧
        ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G.symm := by
  obtain ⟨χ,G,hG,hPG⟩ := punctured_quadratic_line_model_exists L E P hP.continuous hPhom hPsurj
  let : ∀ b,Module ℝ (PuncturedMultiplierFiber L χ b) := fun _ => inferInstanceAs (Module ℝ ℂ)
  let : ∀ b,IsScalarTower ℝ ℂ (PuncturedMultiplierFiber L χ b) := fun _ => inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  let : VectorBundle ℝ ℂ (PuncturedMultiplierFiber L χ) := complexVectorBundleReal _
  let : ContMDiffVectorBundle ∞ ℂ (PuncturedMultiplierFiber L χ) 𝓘(ℝ,ℂ) := complexAnalyticVectorBundleReal _
  have hQ : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
      (puncturedMultiplierCoefficient L χ) := by
    intro v
    obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp (puncturedMultiplierCoefficient_holomorphic L χ v)
    exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le le_top⟩
  refine ⟨χ,G,hG,hPG,?_,?_⟩
  · exact quadraticLineEquiv_contMDiff 𝓘(ℝ,ℂ) (PuncturedMultiplierFiber L χ) E
      (puncturedMultiplierCoefficient L χ) P hQ hP
      (puncturedMultiplierCoefficient_homogeneous L χ) hPhom
      (puncturedMultiplierCoefficient_surjective L χ) hPsurj G hG hPG
  · exact quadraticLineEquiv_symm_contMDiff 𝓘(ℝ,ℂ) (PuncturedMultiplierFiber L χ) E
      (puncturedMultiplierCoefficient L χ) P hQ hP
      (puncturedMultiplierCoefficient_homogeneous L χ) hPhom
      (puncturedMultiplierCoefficient_surjective L χ) hPsurj G hG hPG

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.punctured_holomorphic_quadratic_line_model_exists
#print axioms TwoAxisHelicoid.Paper.punctured_smooth_quadratic_line_model_exists
