import TwoAxisHelicoid.PaperRealizingSpinPrincipalParts
import TwoAxisHelicoid.PaperOnePoleSpinMittagLeffler

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex Module
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,Module ℝ (E b)] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
variable (μ : TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
  (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y) (n : ℕ)

include hμ in
/-- Riemann's lower bound for the genuine single-pole spin-divisor space, in
every genus and for every order. The Dolbeault obstruction takes values in
the dual of the original H⁰, and kernel elements yield actual meromorphic
sections. The only geometric inputs are the spin curve and its local frame. -/
theorem originalSpinCurve_riemann_lower_bound
    (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p∈d.source) (h0 : d p=0)
    (nz : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z)≠0)
    (hu : letI := A.fb;letI := A.vb;letI := A.ha
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,u x⟩ : TotalSpace ℂ E)) p) :
    n ≤ finrank ℂ (boundedPoleSpinSections E μ A p d u n) := by
  let H := surfaceOriginalSpinH0 E μ hμ
  let D := boundedPoleSpinSections E μ A p d u n
  let J := spinLaurentPrincipal (boundedSpinPoleJetLinear E μ A p d u n nz)
  have finiteH : Module.Finite ℂ H := surfaceOriginalSpinH0_finite E μ hμ
  have bounds := original_bounded_spin_pole_space_finite E μ A p d u n hμ hd hp h0 nz hu
  have fdim : finrank ℂ D=finrank ℂ H + finrank ℂ (LinearMap.range J) := bounds.2.1
  have ob := originalSpinCurve_dbar_cokernel_bound E μ hμ A
  let := A.fb
  let := A.vb
  let := A.ha
  obtain ⟨P⟩ := originalSpinAtlas_nonempty_dbarPatchCover (Y:=Y) E
  obtain ⟨C⟩ := spinPrincipalCutChart_exists E p d u hp hu
  obtain ⟨B,spec⟩ := ob P
  let T : Module.Dual ℂ (SpinJetSide n) →ₗ[ℂ] Module.Dual ℂ H := B.comp (spinPolarSourceLinear P C n hd hp h0)
  have inc : LinearMap.ker T ≤ LinearMap.range J := by
    intro ell he
    obtain ⟨s,sol⟩ := (spec (spinPolarSource P C n ell hd hp h0)).1 he
    exact spinPrincipalRange_of_dbar_solution μ A n ell p d u hd hp h0 nz P C hu s sol
  have low := Submodule.finrank_mono inc
  have high := (LinearMap.range T).finrank_le
  have dimV : finrank ℂ (Module.Dual ℂ (SpinJetSide n))=n := by rw [Subspace.dual_finrank_eq];simp [SpinJetSide]
  rw [Subspace.dual_finrank_eq] at high
  have total := T.finrank_range_add_finrank_ker
  rw [dimV] at total
  change n≤finrank ℂ D
  omega

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_riemann_lower_bound
