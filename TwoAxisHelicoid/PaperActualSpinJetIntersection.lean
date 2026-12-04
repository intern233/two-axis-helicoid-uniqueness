import TwoAxisHelicoid.PaperSpinPoleJetsEventuallyInjective

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

/-- Exact algebraic identification of the principal-part kernel with the
intersection of the image plane and the regular coordinate space. -/
def spinPrincipalKernelIntersectionEquiv {D U V : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (J : D →ₗ[ℂ] U × V) (inj : Function.Injective J) :
    LinearMap.ker ((LinearMap.snd ℂ U V).comp J) ≃ₗ[ℂ]
      ↥(LinearMap.range J ⊓ LinearMap.ker (LinearMap.snd ℂ U V)) := by
  let K := LinearMap.ker ((LinearMap.snd ℂ U V).comp J)
  let I := LinearMap.range J ⊓ LinearMap.ker (LinearMap.snd ℂ U V)
  let f : K →ₗ[ℂ] I := (J.comp K.subtype).codRestrict I (fun s=>⟨⟨s.val,rfl⟩,s.property⟩)
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    exact Subtype.ext (inj (congrArg Subtype.val h))
  · rintro ⟨y,⟨x,rfl⟩,hx⟩
    exact ⟨⟨x,hx⟩,rfl⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ)
variable [T2Space Y] [PreconnectedSpace Y] [CompactSpace Y]
variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (hμ : IsSurfaceSpinSquare E μ)

/-- For every genuine compact connected spin curve there is a normalized frame
such that for every sufficiently large n the full bounded-pole section space
embeds as an isotropic Laurent-jet subspace, and its intersection with regular
jets recovers the original H⁰, up to linear isomorphism. Equality to the
orthogonal follows from the single lower bound n ≤ dim H⁰(S(np)). -/
theorem original_spin_curve_eventual_jet_intersection
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0) :
    ∃ (u : ∀ y,E y) (nz : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0) (N : ℕ), 0<N ∧
      (∀ᶠ z in 𝓝 (0:ℂ),nativeSpinSquareFiber E μ (d.symm z) (u (d.symm z))
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)) = 1) ∧
      ∀ n ≥ N,
        let S := boundedPoleSpinSections E μ A p d u n
        let J := boundedSpinPoleJetLinear E μ A p d u n nz
        let F := LinearMap.range J
        let L := LinearMap.ker (LinearMap.snd ℂ (SpinJetSide n) (Module.Dual ℂ (SpinJetSide n)))
        Function.Injective J ∧ Module.Finite ℂ S ∧
        (∀ z ∈ F, ∀ w ∈ F,z.2 w.1 + w.2 z.1 = 0) ∧
        Nonempty (surfaceOriginalSpinH0 E μ hμ ≃ₗ[ℂ] ↥(F ⊓ L)) ∧
        finrank ℂ F = finrank ℂ S ∧ finrank ℂ S ≤ n ∧
        (n ≤ finrank ℂ S → ∀ z,z ∈ F ↔ ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0) := by
  obtain ⟨u,hol,norm⟩ := native_spin_frame_normalized_near E μ A p d hd hp h0 hμ.1 hμ.2.2.1 hμ.2.1
  have nz := normalizedSpinFrame_nonzero E μ d u hμ.2.1 norm
  have hu := hol.self_of_nhds
  obtain ⟨N,inj⟩ := boundedSpinPoleJets_eventually_injective E μ A p d u hμ hd hp h0 nz hu
  refine ⟨u,nz,N+1,by omega,norm,?_⟩
  intro n hn S J F L
  have hinj : Function.Injective J := inj n (by omega)
  have finite := (original_bounded_spin_pole_space_finite E μ A p d u n hμ hd hp h0 nz hu).1
  let e := (spinPoleKernelOriginalEquiv E p d u μ A n hμ hd hp h0 nz hu).trans
    (spinPrincipalKernelIntersectionEquiv J hinj)
  have dim : finrank ℂ F = finrank ℂ S := (LinearEquiv.ofInjective J hinj).finrank_eq.symm
  obtain ⟨iso,ub,orth⟩ := compact_bounded_pole_spin_jet_span hd hp h0 n (by omega)
    (boundedSpinNumerator E μ A p d u n) (fun s=>(boundedSpinNumerator_spec E μ A p d u n s).1)
    (boundedSpinNumerator_product_global E μ A p d u n hμ.1 hμ.2.1 (norm.filter_mono nhdsWithin_le_nhds))
  have eq := boundedSpinPoleJetLinear_range E μ A p d u n nz
  change F = _ at eq
  rw [← eq] at iso ub orth
  exact ⟨hinj,finite,iso,⟨e⟩,dim,dim ▸ ub,fun lower=>orth (dim.symm ▸ lower)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPrincipalKernelIntersectionEquiv
#print axioms TwoAxisHelicoid.Paper.original_spin_curve_eventual_jet_intersection
