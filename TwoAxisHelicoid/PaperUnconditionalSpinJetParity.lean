import TwoAxisHelicoid.PaperSpinRiemannLowerBound
import TwoAxisHelicoid.PaperSpinJetFamilyParity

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
  (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ)

/-- In every genus, the original spinors are an intersection of maximal
isotropic Laurent jet planes, with residue sufficiency, dimension n, and
the geometric parity of the analytic section space all proved internally. -/
theorem originalSpinCurve_exact_residue_jet_parity
    (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p∈d.source) (h0 : d p=0) :
    ∃ (u : ∀ y,E y) (nz : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z)≠0) (N : ℕ), 0<N ∧
      (∀ᶠ z in 𝓝 (0:ℂ),nativeSpinSquareFiber E μ (d.symm z) (u (d.symm z))
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ))=1) ∧
      ∀ n≥N,
        let H := surfaceOriginalSpinH0 E μ hμ
        let D := boundedPoleSpinSections E μ A p d u n
        let J := boundedSpinPoleJetLinear E μ A p d u n nz
        let F := LinearMap.range J
        let L := LinearMap.ker (LinearMap.snd ℂ (SpinJetSide n) (Module.Dual ℂ (SpinJetSide n)))
        Function.Injective J ∧ finrank ℂ D=n ∧ finrank ℂ F=n ∧
        (∀ z,z∈F ↔ ∀ w∈F,z.2 w.1+w.2 z.1=0) ∧ Nonempty (H ≃ₗ[ℂ] ↥(F ⊓ L)) ∧
        (-1:ℝ)^finrank ℂ H=(-1:ℝ)^finrank ℂ (F.map (LinearMap.fst ℂ (SpinJetSide n) (Module.Dual ℂ (SpinJetSide n)))) ∧
        (∀ ell,annihilatesOriginalSpinResidues E μ d u n hμ ell ↔
          ∃ (s : D) (g : ℂ → ℂ),AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
            s.val (d.symm z)=(spinPrincipalNumerator n ell z/z^n+g z) • u (d.symm z)) := by
  obtain ⟨u,hol,norm⟩ := native_spin_frame_normalized_near E μ A p d hd hp h0 hμ.1 hμ.2.2.1 hμ.2.1
  have nz := normalizedSpinFrame_nonzero E μ d u hμ.2.1 norm
  have hu := hol.self_of_nhds
  obtain ⟨N,inj⟩ := boundedSpinPoleJets_eventually_injective E μ A p d u hμ hd hp h0 nz hu
  refine ⟨u,nz,N+1,by omega,norm,?_⟩
  intro n hn H D J F L
  have pos : 0<n := by omega
  have hinj : Function.Injective J := inj n (by omega)
  have := (original_bounded_spin_pole_space_finite E μ A p d u n hμ hd hp h0 nz hu).1
  have : Module.Finite ℂ H := surfaceOriginalSpinH0_finite E μ hμ
  let e := spinPoleKernelOriginalEquiv E p d u μ A n hμ hd hp h0 nz hu
  let meet := e.trans (spinPrincipalKernelIntersectionEquiv J hinj)
  have dim : finrank ℂ F = finrank ℂ D := (LinearEquiv.ofInjective J hinj).finrank_eq.symm
  obtain ⟨iso,ub,maximal⟩ := compact_bounded_pole_spin_jet_span hd hp h0 n pos
    (boundedSpinNumerator E μ A p d u n) (fun s=>(boundedSpinNumerator_spec E μ A p d u n s).1)
    (boundedSpinNumerator_product_global E μ A p d u n hμ.1 hμ.2.1 (norm.filter_mono nhdsWithin_le_nhds))
  have eq := boundedSpinPoleJetLinear_range E μ A p d u n nz
  change F = _ at eq
  rw [←eq] at iso ub maximal
  have low : n≤finrank ℂ D := originalSpinCurve_riemann_lower_bound E μ hμ A p d u n hd hp h0 nz hu
  have both : finrank ℂ F=n := le_antisymm ub (dim ▸ low)
  have orth := maximal both.ge
  have regIso (z : SpinJetSide n × Module.Dual ℂ (SpinJetSide n)) (hz : z∈L)
      (w : SpinJetSide n × Module.Dual ℂ (SpinJetSide n)) (hw : w∈L) : z.2 w.1+w.2 z.1=0 := by
    change z.2=0 at hz
    change w.2=0 at hw
    simp [hz,hw]
  have bij : Function.Bijective (Prod.fst ∘ L.subtype) := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Prod.ext h
      exact x.property.trans y.property.symm
    · intro x
      exact ⟨⟨(x,0),rfl⟩,rfl⟩
  have sign := surfaceOriginalSpinH0_sign_of_residue_jet_intersection E μ hμ F L orth regIso bij meet
  refine ⟨hinj,dim ▸ both,both,orth,⟨meet⟩,sign,?_⟩
  have ii (s t : D) := iso (J s) ⟨s,rfl⟩ (J t) ⟨t,rfl⟩
  have char := (spinPrincipalResidueObstruction J e hinj ii).2.2.2
  have rankV : finrank ℂ (SpinJetSide n)=n := by simp [SpinJetSide]
  rw [rankV] at char
  have same := char.2 low
  intro ell
  have valid : ell ∈ LinearMap.ker (regularSpinTaylorJet J e).dualMap ↔ annihilatesOriginalSpinResidues E μ d u n hμ ell := regularSpinDual_kernel_iff_all_residues E μ A p d u n hμ pos hd hp h0 nz hu ell
  rw [←spinPrincipalRange_iff_prescribed_germ E μ A p d u n nz ell,←valid]
  exact (SetLike.ext_iff.mp same ell).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_exact_residue_jet_parity
