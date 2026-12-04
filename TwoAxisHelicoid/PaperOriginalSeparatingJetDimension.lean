import TwoAxisHelicoid.PaperOriginalChartJetSeparation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex Module
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [∀ b,Module ℝ (E b)]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
variable (μ : TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
  (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ x,E x)

/-- At every separating pole order, independently of its size, the actual
jet plane is maximal isotropic and its regular part is exactly the original
holomorphic spin space. This permits uniform stabilization in a deformation. -/
theorem originalSpinCurve_separating_jet_dimension (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    (hp : p∈d.source) (h0 : d p=0) (nz : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z)≠0)
    (hol : letI := A.fb; letI := A.vb; letI := A.ha
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,u y⟩ : TotalSpace ℂ E)) p)
    (norm : ∀ᶠ z in 𝓝 (0:ℂ),nativeSpinSquareFiber E μ (d.symm z) (u (d.symm z))
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ))=1) (n : ℕ) (pos : 0<n)
    (inj : Injective (boundedSpinPoleJetLinear E μ A p d u n nz)) :
    let H := surfaceOriginalSpinH0 E μ hμ
    let F := LinearMap.range (boundedSpinPoleJetLinear E μ A p d u n nz)
    let L := LinearMap.ker (LinearMap.snd ℂ (SpinJetSide n) (Module.Dual ℂ (SpinJetSide n)))
    finrank ℂ F=n ∧ (∀ z∈F,∀ w∈F,z.2 w.1+w.2 z.1=0) ∧ finrank ℂ H=finrank ℂ (L ⊓ F : Submodule ℂ _) := by
  intro H F L
  let D := boundedPoleSpinSections E μ A p d u n
  let J := boundedSpinPoleJetLinear E μ A p d u n nz
  have := (original_bounded_spin_pole_space_finite E μ A p d u n hμ hd hp h0 nz hol).1
  have : Module.Finite ℂ H := surfaceOriginalSpinH0_finite E μ hμ
  let e := spinPoleKernelOriginalEquiv E p d u μ A n hμ hd hp h0 nz hol
  let meet := e.trans (spinPrincipalKernelIntersectionEquiv J inj)
  have dim : finrank ℂ F=finrank ℂ D := (LinearEquiv.ofInjective J inj).finrank_eq.symm
  obtain ⟨iso,ub,_⟩ := compact_bounded_pole_spin_jet_span hd hp h0 n pos
    (boundedSpinNumerator E μ A p d u n) (fun s=>(boundedSpinNumerator_spec E μ A p d u n s).1)
    (boundedSpinNumerator_product_global E μ A p d u n hμ.1 hμ.2.1 (norm.filter_mono nhdsWithin_le_nhds))
  have eq := boundedSpinPoleJetLinear_range E μ A p d u n nz
  change F=_ at eq
  rw [←eq] at iso ub
  have low := originalSpinCurve_riemann_lower_bound E μ hμ A p d u n hd hp h0 nz hol
  refine ⟨le_antisymm ub (dim ▸ low),iso,?_⟩
  rw [inf_comm]
  exact meet.finrank_eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_separating_jet_dimension

