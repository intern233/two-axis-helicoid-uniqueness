import TwoAxisHelicoid.PaperCompactHolomorphicLineSectionDimension
import TwoAxisHelicoid.PaperGeometricSpinRefinements

/-! The analytic side of Lemma 8.2(6) for every compact Riemann surface and its original
smooth spin square. H⁰ is a subspace of sections of that very line, characterized without
choosing holomorphic frames. -/
set_option linter.style.haveILetI false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1500000

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))

def spinAtlasSectionInclusion (A : SpinHolomorphicAtlas E μ) :
    letI := A.fb
    letI := A.vb
    letI := A.ha
    ContMDiffSection 𝓘(ℂ) ℂ ω E →ₗ[ℂ] (∀ y,E y) := by
  letI := A.fb
  letI := A.vb
  letI := A.ha
  exact { toFun := (↑)
          map_add' := fun _ _=>rfl
          map_smul' := fun _ _=>rfl }

def spinAtlasH0Range (A : SpinHolomorphicAtlas E μ) : Submodule ℂ (∀ y,E y) := by
  letI := A.fb
  letI := A.vb
  letI := A.ha
  exact (spinAtlasSectionInclusion E μ A).range

theorem spinAtlasSectionInclusion_mem_range (A : SpinHolomorphicAtlas E μ) (s : ∀ y,E y) :
    s∈spinAtlasH0Range E μ A ↔
      Continuous (fun y=>(⟨y,s y⟩ : Bundle.TotalSpace ℂ E)) ∧
      ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (fun y=>μ ⟨y,s y⟩) := by
  letI := A.fb
  letI := A.vb
  letI := A.ha
  constructor
  · rintro ⟨t,rfl⟩
    have ct := t.contMDiff.continuous
    refine ⟨ct,fun p=>(A.criterion t p (Eventually.of_forall (fun y=>ct.continuousAt))).mp (t.contMDiff p)⟩
  · rintro ⟨ct,hs⟩
    exact ⟨⟨s,fun p=>(A.criterion s p (Eventually.of_forall (fun y=>ct.continuousAt))).mpr (hs p)⟩,rfl⟩

theorem spinAtlasSectionInclusion_range_independent (A B : SpinHolomorphicAtlas E μ) :
    spinAtlasH0Range E μ A=spinAtlasH0Range E μ B := by
  ext s
  exact (spinAtlasSectionInclusion_mem_range E μ A s).trans (spinAtlasSectionInclusion_mem_range E μ B s).symm

variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
variable (hμ : IsSurfaceSpinSquare E μ)

/-- Original smooth spinors whose sections are continuous and whose squares are holomorphic. -/
def surfaceOriginalSpinH0 : Submodule ℂ (∀ y,E y) :=
  spinAtlasH0Range E μ (spinHolomorphicAtlas_exists E μ hμ).some

theorem surfaceOriginalSpinH0_mem (s : ∀ y,E y) :
    s∈surfaceOriginalSpinH0 E μ hμ ↔
      Continuous (fun y=>(⟨y,s y⟩ : Bundle.TotalSpace ℂ E)) ∧
      ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (fun y=>μ ⟨y,s y⟩) :=
  spinAtlasSectionInclusion_mem_range E μ _ s

/-- All compatible holomorphic atlases give the very same original subspace of sections of E. -/
theorem surfaceOriginalSpinH0_eq_range (A : SpinHolomorphicAtlas E μ) :
    surfaceOriginalSpinH0 E μ hμ=spinAtlasH0Range E μ A :=
  spinAtlasSectionInclusion_range_independent E μ _ A

/-- No topological genus, Arf sign, special atlas, or finite-dimensionality hypothesis. -/
theorem surfaceOriginalSpinH0_finite [PreconnectedSpace Y] [CompactSpace Y] :
    Module.Finite ℂ (surfaceOriginalSpinH0 E μ hμ) := by
  let A := (spinHolomorphicAtlas_exists E μ hμ).some
  rw [surfaceOriginalSpinH0_eq_range E μ hμ A]
  letI := A.fb
  letI := A.vb
  letI := A.ha
  haveI := compactHolomorphicLineSection_finite E
  exact Module.Finite.of_surjective _ (spinAtlasSectionInclusion E μ A).surjective_rangeRestrict

end TwoAxisHelicoid.Paper
