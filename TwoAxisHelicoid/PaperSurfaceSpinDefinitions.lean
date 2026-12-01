import TwoAxisHelicoid.PaperSurfaceSpinHolomorphicSquare
import TwoAxisHelicoid.PaperCotangentSpinLiftSmoothUniqueness

/-! Definition8.1(1) on an arbitrary genuine Riemann surface. The square
map has the actual cotangent TOTAL SPACE as codomain, and smoothness and
isomorphism use the original ordinary vector-bundle atlases. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,Module ℝ (E b)] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

/-- Exactly the four requirements in Definition8.1(1), for a given ordinary
complex line bundle: smooth, fiber-preserving, surjective, homogeneous of degree2. -/
def IsSurfaceSpinSquare (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) : Prop :=
  (∀ v,(μ v).1=v.1) ∧
  (∀ (b : Y) (a : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2)) ∧
  Function.Surjective μ ∧
  ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ μ

variable (F : Y → Type*)
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  [∀ b,Module ℝ (F b)] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]

/-- Actual smooth complex-line isomorphism preserving the actual quadratic
cotangent map. No character label or chosen model enters this definition. -/
def SurfaceSpinIsomorphic
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
    (ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y:=Y)) : Prop :=
  ∃ G : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
    (∀ b,∃ g : E b ≃ₗ[ℂ] F b,∀ v,G ⟨b,v⟩=⟨b,g v⟩) ∧
    (∀ v,ν (G v)=μ v) ∧
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G ∧
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G.symm

omit [IsManifold 𝓘(ℂ) ω Y] [VectorBundle ℂ ℂ E] [∀ b,Module ℝ (E b)]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] in
theorem surfaceSpinIsomorphic_refl
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) :
    SurfaceSpinIsomorphic E E μ μ :=
  ⟨Homeomorph.refl _,fun _=>⟨LinearEquiv.refl ℂ _,fun _=>rfl⟩,fun _=>rfl,contMDiff_id,contMDiff_id⟩

omit [IsManifold 𝓘(ℂ) ω Y] [VectorBundle ℂ ℂ E] [∀ b,Module ℝ (E b)]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
  [VectorBundle ℂ ℂ F] [∀ b,Module ℝ (F b)] [VectorBundle ℝ ℂ F]
  [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)] in
theorem surfaceSpinIsomorphic_symm
    {μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)}
    {ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y:=Y)}
    (h : SurfaceSpinIsomorphic E F μ ν) : SurfaceSpinIsomorphic F E ν μ := by
  obtain ⟨G,hG,hμ,hs,hi⟩:=h
  refine ⟨G.symm,?_,?_,hi,hs⟩
  · intro b
    obtain ⟨g,hg⟩:=hG b
    refine ⟨g.symm,fun v=>?_⟩
    apply G.injective
    rw [G.apply_symm_apply,hg,g.apply_symm_apply]
  · intro v
    simpa only [G.apply_symm_apply] using (hμ (G.symm v)).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surfaceSpinIsomorphic_refl
#print axioms TwoAxisHelicoid.Paper.surfaceSpinIsomorphic_symm
