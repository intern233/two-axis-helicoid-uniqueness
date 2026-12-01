import TwoAxisHelicoid.PaperMinimalConformalSurface
import TwoAxisHelicoid.PaperHarmonicHeightNonconstant
import TwoAxisHelicoid.PaperGeneralSpinorHolomorphic

/-! Holomorphy of the literal spinor lift of a minimal conformal
immersion of any connected Riemann surface. This theorem uses a given
holomorphic spin line and its defining continuous lift; construction of
that line and its holomorphic atlas remains a separate obligation. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [PreconnectedSpace Y]
variable (E : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

theorem minimal_conformal_spinor_holomorphic
    (X : Y → Fin 3 → ℝ) (hX : IsConformalSurfaceImmersion X)
    (minimal : IsMinimalSurfaceMap X)
    (nonconstant : ¬∃ a : ℝ,∀ b : Y,X b 2=a)
    (μ : ∀ b,E b → SurfaceCanonicalFiber b)
    (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,μ v.1 v.2⟩ : SurfaceCotangentTotal (Y:=Y))))
    (hhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
    (hsurj : ∀ b,Function.Surjective (μ b))
    (S : Fin 2 → ∀ b,E b)
    (hS : ∀ i,Continuous (fun b => (⟨b,S i b⟩ : Bundle.TotalSpace ℂ E)))
    (lift : ∀ b,cotangentPairForm E μ b (fun i=>S i b)=surfacePartialX X b) :
    (∀ i,ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun b => (⟨b,S i b⟩ : Bundle.TotalSpace ℂ E))) ∧ S 1≠0 := by
  have harmonic:=minimal_conformal_surface_harmonic hX minimal
  refine ⟨cotangent_spin_pair_holomorphic E μ hμ hhom hsurj S hS ?_,?_⟩
  · intro j
    have eq : (fun b => (⟨b,cotangentPairForm E μ b (fun i=>S i b) j⟩ : SurfaceCotangentTotal (Y:=Y)))=
        (fun b => (⟨b,surfacePartialX X b j⟩ : SurfaceCotangentTotal (Y:=Y))) := by
      funext b
      rw [lift b]
    rw [eq]
    exact harmonicSurfacePartialX_holomorphic X harmonic j
  · apply cotangent_spin_second_nonzero E μ S
    have eq : (fun b=>cotangentPairForm E μ b (fun i=>S i b) 2)=
        (fun b=>surfacePartialX X b 2) := by
      funext b
      rw [lift b]
    rw [eq]
    exact harmonicSurface_height_nonzero X harmonic nonconstant

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.minimal_conformal_spinor_holomorphic
