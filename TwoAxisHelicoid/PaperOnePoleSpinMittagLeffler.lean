import TwoAxisHelicoid.PaperOriginalSpinResidueObstruction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ)
variable [T2Space Y] [PreconnectedSpace Y] [CompactSpace Y]
variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (hμ : IsSurfaceSpinSquare E μ)

/-- For one sufficiently large marked pole, the Riemann lower bound is equivalent
to the precise one-point Mittag–Leffler assertion: every prescribed Laurent part
with zero residues against all global holomorphic spinors is realized modulo a
holomorphic germ by a genuine global spin section. The necessity and the exact
codimension of the compatible data are unconditional. -/
theorem originalSpinCurve_onePoleMittagLeffler_iff_dim_ge
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0) :
    ∃ (u : ∀ y,E y) (nz : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0) (N : ℕ), 0<N ∧
      (∀ᶠ z in 𝓝 (0:ℂ),nativeSpinSquareFiber E μ (d.symm z) (u (d.symm z))
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)) = 1) ∧
      ∀ n ≥ N,
        let D := boundedPoleSpinSections E μ A p d u n
        let J := boundedSpinPoleJetLinear E μ A p d u n nz
        let V := Module.Dual ℂ (SpinJetSide n)
        let admissible := annihilatesOriginalSpinResidues E μ d u n hμ
        let realizes := fun ell : V => ∃ (s : D) (g : ℂ → ℂ),AnalyticAt ℂ g 0 ∧
          ∀ᶠ z in 𝓝[≠] (0:ℂ),s.val (d.symm z) = (spinPrincipalNumerator n ell z/z^n + g z) • u (d.symm z)
        ∃ O : V →ₗ[ℂ] Module.Dual ℂ (surfaceOriginalSpinH0 E μ hμ),
          Function.Surjective O ∧
          (∀ ell,ell ∈ LinearMap.ker O ↔ admissible ell) ∧
          (∀ ell,ell ∈ LinearMap.range (spinLaurentPrincipal J) ↔ realizes ell) ∧
          (∀ ell,realizes ell → admissible ell) ∧
          finrank ℂ (LinearMap.ker O) + finrank ℂ (surfaceOriginalSpinH0 E μ hμ) = n ∧
          (n ≤ finrank ℂ D ↔ ∀ ell,admissible ell → realizes ell) := by
  obtain ⟨u,hol,norm⟩ := native_spin_frame_normalized_near E μ A p d hd hp h0 hμ.1 hμ.2.2.1 hμ.2.1
  have nz := normalizedSpinFrame_nonzero E μ d u hμ.2.1 norm
  have hu := hol.self_of_nhds
  obtain ⟨N,separate⟩ := boundedSpinPoleJets_eventually_injective E μ A p d u hμ hd hp h0 nz hu
  refine ⟨u,nz,N+1,by omega,norm,?_⟩
  intro n hn D J V admissible realizes
  have pos : 0<n := by omega
  let H := surfaceOriginalSpinH0 E μ hμ
  have : Module.Finite ℂ H := surfaceOriginalSpinH0_finite E μ hμ
  have : Module.Finite ℂ D := (original_bounded_spin_pole_space_finite E μ A p d u n hμ hd hp h0 nz hu).1
  let e := spinPoleKernelOriginalEquiv E p d u μ A n hμ hd hp h0 nz hu
  let O := (regularSpinTaylorJet J e).dualMap
  have orth := (compact_bounded_pole_spin_jet_span hd hp h0 n pos
    (boundedSpinNumerator E μ A p d u n) (fun s=>(boundedSpinNumerator_spec E μ A p d u n s).1)
    (boundedSpinNumerator_product_global E μ A p d u n hμ.1 hμ.2.1 (norm.filter_mono nhdsWithin_le_nhds))).1
  rw [← boundedSpinPoleJetLinear_range E μ A p d u n nz] at orth
  have iso (s t : D) := orth (J s) ⟨s,rfl⟩ (J t) ⟨t,rfl⟩
  obtain ⟨sur,incl,dims,char⟩ := spinPrincipalResidueObstruction J e (separate n (by omega)) iso
  have rankV : finrank ℂ (SpinJetSide n) = n := by simp [SpinJetSide]
  rw [rankV] at dims char
  have valid (ell : V) : ell ∈ LinearMap.ker O ↔ admissible ell :=
    regularSpinDual_kernel_iff_all_residues E μ A p d u n hμ pos hd hp h0 nz hu ell
  have realize (ell : V) : ell ∈ LinearMap.range (spinLaurentPrincipal J) ↔ realizes ell :=
    spinPrincipalRange_iff_prescribed_germ E μ A p d u n nz ell
  refine ⟨O,sur,valid,realize,fun ell h=>(valid ell).1 (incl ((realize ell).2 h)),dims,?_⟩
  constructor
  · intro dim ell ha
    exact (realize ell).1 ((char.2 dim).symm ▸ (valid ell).2 ha)
  · intro global
    apply char.1 (le_antisymm incl ?_)
    intro ell hx
    exact (realize ell).2 (global ell ((valid ell).1 hx))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_onePoleMittagLeffler_iff_dim_ge
