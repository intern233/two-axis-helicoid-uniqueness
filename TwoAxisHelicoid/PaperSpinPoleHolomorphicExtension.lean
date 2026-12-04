import TwoAxisHelicoid.PaperSpinPolePartRemovable
import TwoAxisHelicoid.PaperOnePointSpinJets

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y)
section Atlas
variable [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- Divide one genuine holomorphic section by a holomorphic local frame in any
centered coordinate of the maximal complex atlas. -/
theorem spinSection_localFrame_coordinate
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0)
    (hu : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,u x⟩ : TotalSpace ℂ E)) p)
    (nu : u p ≠ 0) (S : ContMDiffSection 𝓘(ℂ) ℂ ω E) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), S (d.symm z) = g z • u (d.symm z) := by
  let e := trivializationAt ℂ E p
  let coord (s : ∀ y,E y) (z : ℂ) := (e ⟨d.symm z,s (d.symm z)⟩).2
  have ep : p ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E p
  have t : (0:ℂ) ∈ d.target := h0 ▸ d.map_source hp
  have cp : d.symm 0 = p := h0 ▸ d.left_inv hp
  have co (s : ∀ y,E y) (hs : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun y=>(⟨y,s y⟩ : TotalSpace ℂ E)) p) : AnalyticAt ℂ (coord s) 0 := by
    have a := (e.contMDiffAt_section_iff ep).mp hs
    rw [← cp] at a
    exact (a.comp 0 (contMDiffAt_symm_of_mem_maximalAtlas hd t)).contDiffAt.analyticAt
  have den : coord u 0 ≠ 0 := by
    change (e ⟨d.symm 0,u (d.symm 0)⟩).2 ≠ 0
    rw [cp]
    intro eq
    apply nu
    apply (e.linearEquivAt ℂ p ep).injective
    exact eq.trans (map_zero _).symm
  have near : ∀ᶠ z in 𝓝 (0:ℂ), d.symm z ∈ e.baseSet :=
    (d.symm.continuousAt t).eventually (cp ▸ e.open_baseSet.mem_nhds ep)
  let g (z : ℂ) := coord S z / coord u z
  refine ⟨g,(co S (S.contMDiff p)).div (co u hu) den,?_⟩
  filter_upwards [near,(co u hu).continuousAt.eventually_ne den] with z hz nz
  apply (e.linearEquivAt ℂ _ hz).injective
  rw [map_smul]
  change coord S z = (coord S z / coord u z) * coord u z
  rw [div_mul_cancel₀ _ nz]

omit [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
/-- Fill the missing value by the actual coordinate germ of a bounded section. -/
theorem spinSection_extend_across_chart [T1Space Y]
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0)
    (hu : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,u x⟩ : TotalSpace ℂ E)) p)
    (s : ∀ y,E y) (regular : ∀ y, y ≠ p → ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun x=>(⟨x,s x⟩ : TotalSpace ℂ E)) y)
    (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0)
    (rep : ∀ᶠ z in 𝓝[≠] (0:ℂ), s (d.symm z) = g z • u (d.symm z)) :
    ∃ S : ContMDiffSection 𝓘(ℂ) ℂ ω E, ∀ y,y ≠ p → S y = s y := by
  classical
  let S (y : Y) : E y := if y=p then g (d y) • u y else s y
  have agree : ∀ᶠ y in 𝓝 p, S y = g (d y) • u y := by
    have rp := eventually_nhdsWithin_iff.mp rep
    rw [← h0] at rp
    filter_upwards [(d.continuousAt hp).eventually rp,d.open_source.mem_nhds hp] with y hy ys
    by_cases yp : y=p
    · simp [S,yp]
    · have nz : d y ≠ d p := fun eq=>yp (d.injOn ys hp eq)
      have repY : s (d.symm (d y)) = g (d y) • u (d.symm (d y)) := hy nz
      rw [d.left_inv ys] at repY
      simpa [S,yp] using repY
  refine ⟨⟨S,?_⟩,fun y hy => by change S y = s y; simp [S,hy]⟩
  intro y
  by_cases eq : y=p
  · subst y
    have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun x=>g (d x)) p := by
      apply ContMDiffAt.comp p _ (contMDiffAt_of_mem_maximalAtlas hd hp)
      rw [h0]
      exact hg.contDiffAt.contMDiffAt
    exact (hc.smul_section hu).congr_of_eventuallyEq (by
      filter_upwards [agree] with y hy using congrArg (fun v : E y => (⟨y,v⟩ : TotalSpace ℂ E)) hy)
  · apply (regular y eq).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds eq] with x hx
    have ne : x ≠ p := hx
    simp [S,ne]

end Atlas

variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (n : ℕ)

/-- The principal-part kernel consists exactly of punctured restrictions of
the original spin bundle's holomorphic sections. -/
theorem boundedSpinPolePart_zero_iff_originalH0 [T1Space Y]
    [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (hμ : IsSurfaceSpinSquare E μ)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0)
    (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0)
    (hu : letI := A.fb; letI := A.vb; letI := A.ha
          ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,u y⟩ : TotalSpace ℂ E)) p)
    (s : boundedPoleSpinSections E μ A p d u n) :
    (boundedSpinPoleJetLinear E μ A p d u n nonzero s).2 = 0 ↔
      ∃ S : surfaceOriginalSpinH0 E μ hμ, ∀ y,y ≠ p → S.val y = s.val y := by
  let H := surfaceOriginalSpinH0 E μ hμ
  have HH : H = spinAtlasH0Range E μ A := surfaceOriginalSpinH0_eq_range E μ hμ A
  let lift := originalH0ToAtlasSections E μ hμ A
  have lifts (S : H) (y : Y) : lift S y = S.val y := originalH0ToAtlasSections_value E μ hμ A S y
  let := A.fb
  let := A.vb
  let := A.ha
  rw [boundedSpinPolePart_zero_iff E μ A p d u n nonzero s]
  have cp : d.symm 0 = p := h0 ▸ d.left_inv hp
  constructor
  · rintro ⟨g,hg,hr⟩
    obtain ⟨S,hS⟩ := spinSection_extend_across_chart E p d u hd hp h0 hu s.val
      (((boundedPoleSpinSections_mem E μ A p d u n s).mp s.property).2.1) g hg hr
    have inH : (fun y=>S y) ∈ H := by
      rw [HH]
      exact ⟨S,rfl⟩
    exact ⟨⟨_,inH⟩,hS⟩
  · rintro ⟨S,hS⟩
    have nu : u p ≠ 0 := cp ▸ nonzero.self_of_nhds
    obtain ⟨g,hg,h⟩ := spinSection_localFrame_coordinate E p d u hd hp h0 hu nu
      (lift S)
    refine ⟨g,hg,?_⟩
    have target : (0:ℂ) ∈ d.target := h0 ▸ d.map_source hp
    have near : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ d.target := d.open_target.mem_nhds target
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,
      near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz zt zn
    have yp : d.symm z ≠ p := fun eq=>zn ((d.right_inv zt).symm.trans ((congrArg d eq).trans h0))
    rw [lifts,hS _ yp] at hz
    exact hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSection_localFrame_coordinate
#print axioms TwoAxisHelicoid.Paper.spinSection_extend_across_chart
#print axioms TwoAxisHelicoid.Paper.boundedSpinPolePart_zero_iff_originalH0
