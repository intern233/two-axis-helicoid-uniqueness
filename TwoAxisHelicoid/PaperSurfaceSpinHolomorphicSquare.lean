import TwoAxisHelicoid.PaperQuadraticBundleSectionModel
import TwoAxisHelicoid.PaperCotangentSpinLiftUniqueness
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! Literal holomorphy of cotangent-valued squares on an arbitrary actual
Riemann surface, including every zero of the section. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2400000

def complexCovectorCoefficientEquiv : (ℂ →L[ℂ] ℂ) ≃L[ℂ] ℂ where
  toFun f:=f 1
  invFun c:=c • ContinuousLinearMap.id ℂ ℂ
  left_inv f:=by
    apply ContinuousLinearMap.ext
    intro z
    change f 1*z=f z
    have h:=f.map_smul z 1
    change f (z*1)=z*f 1 at h
    simpa only [mul_one,mul_comm] using h.symm
  right_inv c:=by change c*1=c;exact mul_one c
  map_add' f g:=rfl
  map_smul' c f:=rfl
  continuous_toFun:=(ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).continuous
  continuous_invFun:=continuous_id.smul continuous_const

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]

abbrev SurfaceCotangentTotal := Bundle.TotalSpace (ℂ →L[ℂ] ℂ)
  (fun b : Y => TangentSpace 𝓘(ℂ) b →L[ℂ] Bundle.Trivial Y ℂ b)

variable (E : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (μ : ∀ b,E b → SurfaceCanonicalFiber b)
  (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
    (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,μ v.1 v.2⟩ : SurfaceCotangentTotal (Y:=Y))))
  (hhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hsurj : ∀ b,Function.Surjective (μ b))

include hμ hhom hsurj in
theorem surface_spin_section_holomorphic_iff_square
    (S : ∀ b,E b) (q : Y)
    (hc : ∀ᶠ b in 𝓝 q,ContinuousAt (fun x => (⟨x,S x⟩ : Bundle.TotalSpace ℂ E)) b) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x => (⟨x,S x⟩ : Bundle.TotalSpace ℂ E)) q ↔
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun x => (⟨x,μ x (S x)⟩ : SurfaceCotangentTotal (Y:=Y))) q :=
  quadraticModel_section_holomorphic_iff complexCovectorCoefficientEquiv E
    (fun b : Y => TangentSpace 𝓘(ℂ) b →L[ℂ] Bundle.Trivial Y ℂ b) μ hμ hhom hsurj S q hc

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surface_spin_section_holomorphic_iff_square
