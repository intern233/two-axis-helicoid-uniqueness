import TwoAxisHelicoid.PaperSpinPoleKernelEquivalence
import Mathlib.RingTheory.Finiteness.Finsupp

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y) (n : ℕ)
variable [T1Space Y] [PreconnectedSpace Y] [CompactSpace Y]
variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
  [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (hμ : IsSurfaceSpinSquare E μ)

/-- Rank-nullity for the actual principal parts, valid for every pole bound and
all genera. In particular a new allowed pole coefficient increases dimension
by at most one relative to the dimension of holomorphic spin sections. -/
theorem original_bounded_spin_pole_space_finite
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0)
    (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0)
    (hu : letI := A.fb; letI := A.vb; letI := A.ha
          ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,u y⟩ : TotalSpace ℂ E)) p) :
    let S := boundedPoleSpinSections E μ A p d u n
    let f := (LinearMap.snd ℂ _ _).comp (boundedSpinPoleJetLinear E μ A p d u n nonzero)
    let H := surfaceOriginalSpinH0 E μ hμ
    Module.Finite ℂ S ∧ finrank ℂ S = finrank ℂ H + finrank ℂ (LinearMap.range f) ∧
      finrank ℂ H ≤ finrank ℂ S ∧ finrank ℂ S ≤ finrank ℂ H + n := by
  intro S f H
  have : Module.Finite ℂ H := surfaceOriginalSpinH0_finite E μ hμ
  let e := spinPoleKernelOriginalEquiv E p d u μ A n hμ hd hp h0 nonzero hu
  have : Module.Finite ℂ (LinearMap.ker f) := Module.Finite.of_surjective e.toLinearMap e.surjective
  have : Module.Finite ℂ (S ⧸ LinearMap.ker f) :=
    Module.Finite.of_injective f.quotKerEquivRange.toLinearMap f.quotKerEquivRange.injective
  have : Module.Finite ℂ S := Module.Finite.of_submodule_quotient (LinearMap.ker f)
  have dim : finrank ℂ (LinearMap.ker f) = finrank ℂ H := e.finrank_eq.symm
  have eq := f.finrank_range_add_finrank_ker
  rw [dim,add_comm] at eq
  have upper := (LinearMap.range f).finrank_le
  have N : finrank ℂ (Module.Dual ℂ (SpinJetSide n)) = n := by
    rw [Subspace.dual_finrank_eq]
    simp [SpinJetSide]
  rw [N] at upper
  change finrank ℂ H + finrank ℂ (LinearMap.range f) = finrank ℂ S at eq
  change finrank ℂ (LinearMap.range f) ≤ n at upper
  exact ⟨inferInstance,eq.symm,eq ▸ Nat.le_add_right _ _,eq ▸ Nat.add_le_add_left upper _⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_bounded_spin_pole_space_finite
