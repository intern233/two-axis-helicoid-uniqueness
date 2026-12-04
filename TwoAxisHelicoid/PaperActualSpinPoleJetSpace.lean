import TwoAxisHelicoid.PaperUnitSpinFrameAtPoint

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (p : Y) (d : OpenPartialHomeomorph Y ℂ)

/-- Holomorphic coordinate spin frame, with its square exactly dz throughout a
neighborhood of the marked point. It is built from fiberwise surjectivity, using an
analytic local inverse square root of the holomorphic square coefficient. -/
theorem native_spin_frame_normalized_near
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0)
    (base : ∀ v,(μ v).1=v.1) (onto : Function.Surjective μ)
    (sq : ∀ y (c : ℂ) (v : E y),nativeSpinSquareFiber E μ y (c • v) = c^2 • nativeSpinSquareFiber E μ y v) :
    letI := A.fb
    letI := A.vb
    letI := A.ha
    ∃ u : ∀ y,E y, (∀ᶠ y in 𝓝 p,
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,u x⟩ : TotalSpace ℂ E)) y) ∧
      ∀ᶠ z in 𝓝 (0:ℂ),
        nativeSpinSquareFiber E μ (d.symm z) (u (d.symm z)) (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)) = 1 := by
  let := A.fb
  let := A.vb
  let := A.ha
  obtain ⟨v,hv,hw,h1⟩ := spin_frame_square_unit_at_center E μ A base onto p d hd hp h0
  let W := nativePunctureFormCoefficient (fun y=> nativeSpinSquareFiber E μ y (v y)) d
  let a (z : ℂ) := (Complex.sqrt (W z))⁻¹
  have atOne : W 0 = 1 := h1
  have cut : W 0 ∈ Complex.slitPlane := by rw [atOne]; exact Or.inl (by norm_num)
  have rootHol : AnalyticAt ℂ Complex.sqrt (W 0) :=
    Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds cut)
  have root0 : Complex.sqrt (W 0) ≠ 0 := by simp [atOne]
  have aHol : AnalyticAt ℂ a 0 := (rootHol.comp hw).inv root0
  have aNear : ∀ᶠ y in 𝓝 p, AnalyticAt ℂ a (d y) := by
    apply (d.continuousAt hp).tendsto.eventually
    rw [h0]
    exact aHol.eventually_analyticAt
  refine ⟨fun y => (a (d y)) • v y,?_,?_⟩
  · filter_upwards [hv,aNear,d.open_source.mem_nhds hp] with y hy ha yd
    exact (ha.contDiffAt.contMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas hd yd)).smul_section hy
  · have target : (0:ℂ) ∈ d.target := h0 ▸ d.map_source hp
    have n : ∀ᶠ z in 𝓝 (0:ℂ), W z ≠ 0 := hw.continuousAt.eventually_ne (atOne.trans_ne one_ne_zero)
    filter_upwards [d.open_target.mem_nhds target,n] with z hz nz
    rw [d.right_inv hz,sq]
    change (Complex.sqrt (W z))⁻¹ ^ 2 * W z = 1
    rw [inv_pow,complex_sqrt_square,inv_mul_cancel₀ nz]

/-- For an arbitrary original spin bundle, the vector space of global sections
with pole order at most n has an isotropic residue jet image of dimension at
most n. The spin frame and all global product differentials are internal. -/
theorem original_bounded_spin_residue_jet_span
    [T2Space Y] [CompactSpace Y] [∀ b, Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (hμ : IsSurfaceSpinSquare E μ)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0) :
    letI := A.fb
    letI := A.vb
    letI := A.ha
    ∃ u : ∀ y,E y, (∀ᶠ y in 𝓝 p,
      ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,u x⟩ : TotalSpace ℂ E)) y) ∧
      (∀ᶠ z in 𝓝 (0:ℂ),
        nativeSpinSquareFiber E μ (d.symm z) (u (d.symm z)) (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)) = 1) ∧
      ∀ n : ℕ, 0 < n →
        let f := boundedSpinNumerator E μ A p d u n
        let J := fun s => splitLaurentJet n (spinTaylorCoefficient (f s))
        let F := Submodule.span ℂ (Set.range J)
        (∀ z ∈ F, ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0) ∧ finrank ℂ F ≤ n ∧
        (n ≤ finrank ℂ F → ∀ z, z ∈ F ↔ ∀ w ∈ F, z.2 w.1 + w.2 z.1 = 0) := by
  let := A.fb
  let := A.vb
  let := A.ha
  obtain ⟨u,hol,norm⟩ := native_spin_frame_normalized_near E μ A p d hd hp h0 hμ.1 hμ.2.2.1 hμ.2.1
  refine ⟨u,hol,norm,?_⟩
  intro n positive
  apply compact_bounded_pole_spin_jet_span hd hp h0 n positive _
  · exact fun s => (boundedSpinNumerator_spec E μ A p d u n s).1
  · exact boundedSpinNumerator_product_global E μ A p d u n hμ.1 hμ.2.1 (norm.filter_mono nhdsWithin_le_nhds)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.native_spin_frame_normalized_near
#print axioms TwoAxisHelicoid.Paper.original_bounded_spin_residue_jet_span
