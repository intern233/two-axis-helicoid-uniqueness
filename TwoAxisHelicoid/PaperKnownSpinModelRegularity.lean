import TwoAxisHelicoid.PaperPuncturedSmoothSpinExtension
import TwoAxisHelicoid.PaperPuncturedHolomorphicSpinExtension

/-! Once the actual character has been determined, ordinary smooth or
holomorphic spin axioms upgrade its model isomorphism in the given atlas. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
variable (L : PeriodPair) (E : PuncturedPeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal L)
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1.1=v.1.1)
  (hhom : ∀ (b : PuncturedPeriodTorus L) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).1.2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).1.2))
  (hsurj : Function.Surjective μ)

include hbase hhom hsurj in
theorem knownPuncturedSpinModel_smooth
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (hμ : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ (fun v => (μ v).1))
    (χ : L.lattice →+ ZMod 2) (known : HasPuncturedSpinModel L E μ χ) :
    HasSmoothPuncturedSpinExtension L E μ χ := by
  obtain ⟨ψ,hψ⟩ := punctured_smooth_spin_extension_exists L E μ hμ hbase hhom hsurj
  have hc : Continuous μ := hμ.continuous.subtype_mk (fun v => (μ v).2)
  obtain ⟨η,_,unique⟩ := punctured_spin_line_model_unique L E μ hc hbase hhom hsurj
  have eq : χ=ψ := (unique χ known).trans
    (unique ψ (smoothPuncturedSpinExtension_forget L E μ ψ hψ)).symm
  rw [eq]
  exact hψ

include hbase hhom hsurj in
theorem knownPuncturedSpinModel_holomorphic
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ))
      (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (fun v => (μ v).1))
    (χ : L.lattice →+ ZMod 2) (known : HasPuncturedSpinModel L E μ χ) :
    HasHolomorphicPuncturedSpinExtension L E μ χ := by
  obtain ⟨ψ,hψ⟩ := punctured_holomorphic_spin_extension_exists L E μ hμ hbase hhom hsurj
  have hc : Continuous μ := hμ.continuous.subtype_mk (fun v => (μ v).2)
  obtain ⟨η,_,unique⟩ := punctured_spin_line_model_unique L E μ hc hbase hhom hsurj
  have eq : χ=ψ := (unique χ known).trans
    (unique ψ (holomorphicPuncturedSpinExtension_forget L E μ ψ hψ)).symm
  rw [eq]
  exact hψ

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.knownPuncturedSpinModel_smooth
#print axioms TwoAxisHelicoid.Paper.knownPuncturedSpinModel_holomorphic
