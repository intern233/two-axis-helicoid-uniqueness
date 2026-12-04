import TwoAxisHelicoid.PaperSpinLaurentMatching

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y) (n : ℕ)
variable [T1Space Y] [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (hμ : IsSurfaceSpinSquare E μ)

/-- Each genuine holomorphic section is tested by the actual puncture residue of
the product of its frame coefficient with the requested principal part. -/
def annihilatesOriginalSpinResidues (ell : Module.Dual ℂ (SpinJetSide n)) : Prop :=
  ∀ (S : surfaceOriginalSpinH0 E μ hμ) (g : ℂ → ℂ),AnalyticAt ℂ g 0 →
    (∀ᶠ z in 𝓝[≠] (0:ℂ), S.val (d.symm z) = g z • u (d.symm z)) →
    HasPunctureResidue (fun z=>(spinPrincipalNumerator n ell z/z^n)*g z) 0

/-- The abstract obstruction is exactly the vanishing of contour residues
against all original H⁰ spinors, without choosing Taylor data for them. -/
theorem regularSpinDual_kernel_iff_all_residues (pos : 0<n)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0)
    (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0)
    (hu : letI := A.fb; letI := A.vb; letI := A.ha
          ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,u y⟩ : TotalSpace ℂ E)) p)
    (ell : Module.Dual ℂ (SpinJetSide n)) :
    let J := boundedSpinPoleJetLinear E μ A p d u n nonzero
    let e := spinPoleKernelOriginalEquiv E p d u μ A n hμ hd hp h0 nonzero hu
    ell ∈ LinearMap.ker (regularSpinTaylorJet J e).dualMap ↔ annihilatesOriginalSpinResidues E μ d u n hμ ell := by
  intro J e
  let H := surfaceOriginalSpinH0 E μ hμ
  let G := regularSpinTaylorJet J e
  let lift := originalH0ToAtlasSections E μ hμ A
  have vals (S : H) (y : Y) : lift S y = S.val y := originalH0ToAtlasSections_value E μ hμ A S y
  have matching (S : H) {y : Y} (hy : y ≠ p) : (e S).val.val y = S.val y :=
    spinPuncturedRestriction_off E p _ hy
  have near : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ d.target := d.open_target.mem_nhds (h0 ▸ d.map_source hp)
  have cp : d.symm 0 = p := h0 ▸ d.left_inv hp
  have residue (S : H) (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0)
      (rep : ∀ᶠ z in 𝓝[≠] (0:ℂ), S.val (d.symm z) = g z • u (d.symm z)) :
      HasPunctureResidue (fun z=>(spinPrincipalNumerator n ell z/z^n)*g z) (ell (G S)) := by
    have rep' : ∀ᶠ z in 𝓝[≠] (0:ℂ),(e S).val.val (d.symm z) = g z • u (d.symm z) := by
      filter_upwards [rep,near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz zt zn
      have yp : d.symm z ≠ p := fun eq=>zn ((d.right_inv zt).symm.trans ((congrArg d eq).trans h0))
      exact (matching S yp).trans hz
    have eq : G S = fun i : Fin n=>spinTaylorCoefficient g i.val := funext
      (boundedSpin_regular_coordinates_of_germ E μ A p d u n nonzero (e S).val g hg rep')
    rw [eq]
    exact spinPrincipalNumerator_times_regular_residue n pos ell g hg
  constructor
  · intro hx S g hg rep
    have zero : ell (G S) = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) S
    rw [← zero]
    exact residue S g hg rep
  · intro vanish
    apply LinearMap.ext
    intro S
    let := A.fb
    let := A.vb
    let := A.ha
    obtain ⟨g,hg,localRep⟩ := spinSection_localFrame_coordinate E p d u hd hp h0 hu (cp ▸ nonzero.self_of_nhds) (lift S)
    have rep : ∀ᶠ z in 𝓝[≠] (0:ℂ),S.val (d.symm z) = g z • u (d.symm z) := by
      filter_upwards [localRep.filter_mono nhdsWithin_le_nhds] with z h
      exact (vals S _).symm.trans h
    exact (residue S g hg rep).unique (vanish S g hg rep)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regularSpinDual_kernel_iff_all_residues
