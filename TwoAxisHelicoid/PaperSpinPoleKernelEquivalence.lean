import TwoAxisHelicoid.PaperSpinPoleHolomorphicExtension

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle Module
open scoped Topology ContDiff Manifold

variable {Y : Type*}
variable (E : Y → Type*) [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]

/-- Extend a section restricted to the punctured curve by the zero vector at
the single omitted point, the representative used by boundedPoleSpinSections. -/
def spinPuncturedRestriction (p : Y) : (∀ y,E y) →ₗ[ℂ] (∀ y,E y) := by
  classical
  exact {
    toFun := fun s y => if y=p then 0 else s y
    map_add' := fun s t => by funext y; by_cases eq : y=p <;> simp [eq]
    map_smul' := fun c s => by funext y; by_cases eq : y=p <;> simp [eq] }

theorem spinPuncturedRestriction_at (p : Y) (s : ∀ y,E y) : spinPuncturedRestriction E p s p = 0 := by
  classical
  simp [spinPuncturedRestriction]

theorem spinPuncturedRestriction_off (p : Y) (s : ∀ y,E y) {y : Y} (hy : y ≠ p) :
    spinPuncturedRestriction E p s y = s y := by
  classical
  simp [spinPuncturedRestriction,hy]

variable [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [∀ b,TopologicalSpace (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
variable (p : Y) (d : OpenPartialHomeomorph Y ℂ) (u : ∀ y,E y)

theorem spinHolomorphicSection_unique_off_point [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (S T : ContMDiffSection 𝓘(ℂ) ℂ ω E) (eq : ∀ y,y ≠ p → S y=T y) : S=T := by
  apply ContMDiffSection.ext
  intro y
  by_cases yp : y=p
  · subst y
    let c := chartAt ℂ p
    let e := trivializationAt ℂ E p
    have ps : p ∈ c.source := mem_chart_source ℂ p
    have ep : p ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E p
    have target : ∀ᶠ z in 𝓝 (c p), z ∈ c.target := c.open_target.mem_nhds (c.map_source ps)
    have germ : bundleSectionLocalCoefficient E S p p =ᶠ[𝓝[≠] (c p)] bundleSectionLocalCoefficient E T p p := by
      filter_upwards [target.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z zt zn
      have ne : c.symm z ≠ p := fun h=>zn ((c.right_inv zt).symm.trans (congrArg c h))
      change (e ⟨c.symm z,S (c.symm z)⟩).2 = (e ⟨c.symm z,T (c.symm z)⟩).2
      rw [eq _ ne]
    have val := tendsto_nhds_unique_of_eventuallyEq
      (holomorphicSectionCoefficient_self E S p).continuousAt.continuousWithinAt
      (holomorphicSectionCoefficient_self E T p).continuousAt.continuousWithinAt germ
    change (e ⟨c.symm (c p),S (c.symm (c p))⟩).2 = (e ⟨c.symm (c p),T (c.symm (c p))⟩).2 at val
    rw [c.left_inv ps] at val
    exact (e.linearEquivAt ℂ p ep).injective val
  · exact eq y yp

variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y))
variable (A : SpinHolomorphicAtlas E μ) (n : ℕ)
variable [T1Space Y] [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
  [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (hμ : IsSurfaceSpinSquare E μ)

private theorem spinPuncturedRestriction_mem
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0)
    (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0)
    (hu : letI := A.fb; letI := A.vb; letI := A.ha
          ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,u y⟩ : TotalSpace ℂ E)) p)
    (s : surfaceOriginalSpinH0 E μ hμ) :
    spinPuncturedRestriction E p s ∈ boundedPoleSpinSections E μ A p d u n := by
  let S := originalH0ToAtlasSections E μ hμ A s
  have v (y : Y) : S y = s.val y := originalH0ToAtlasSections_value E μ hμ A s y
  let := A.fb
  let := A.vb
  let := A.ha
  apply (boundedPoleSpinSections_mem E μ A p d u n _).2
  refine ⟨spinPuncturedRestriction_at E p s,?_,?_⟩
  · intro y yn
    apply (S.contMDiff y).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds yn] with x xn
    rw [spinPuncturedRestriction_off E p _ xn,v]
  · have cp : d.symm 0 = p := h0 ▸ d.left_inv hp
    obtain ⟨g,hg,hgRep⟩ := spinSection_localFrame_coordinate E p d u hd hp h0 hu (cp ▸ nonzero.self_of_nhds) S
    refine ⟨fun z=>z^n*g z,(analyticAt_id.pow n).mul hg,?_⟩
    have t : (0:ℂ) ∈ d.target := h0 ▸ d.map_source hp
    have near : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ d.target := d.open_target.mem_nhds t
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,hgRep.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with z zt h zn
    have yp : d.symm z ≠ p := fun eq=>zn ((d.right_inv zt).symm.trans ((congrArg d eq).trans h0))
    rw [spinPuncturedRestriction_off E p _ yp,mul_div_cancel_left₀ _ (pow_ne_zero n zn),← v]
    exact h

/-- The kernel of the pole component is linearly isomorphic to the original H⁰.
This also controls the size of the bounded meromorphic section space before any
Riemann--Roch existence statement for prescribed pole data. -/
def spinPoleKernelOriginalEquiv
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p ∈ d.source) (h0 : d p = 0)
    (nonzero : ∀ᶠ z in 𝓝 (0:ℂ),u (d.symm z) ≠ 0)
    (hu : letI := A.fb; letI := A.vb; letI := A.ha
          ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,u y⟩ : TotalSpace ℂ E)) p) :
    surfaceOriginalSpinH0 E μ hμ ≃ₗ[ℂ]
      (LinearMap.ker ((LinearMap.snd ℂ _ _).comp (boundedSpinPoleJetLinear E μ A p d u n nonzero))) := by
  let H := surfaceOriginalSpinH0 E μ hμ
  let P := boundedPoleSpinSections E μ A p d u n
  let J := boundedSpinPoleJetLinear E μ A p d u n nonzero
  let K := LinearMap.ker ((LinearMap.snd ℂ _ _).comp J)
  let R : H →ₗ[ℂ] P := ((spinPuncturedRestriction E p).comp H.subtype).codRestrict P
    (spinPuncturedRestriction_mem E p d u μ A n hμ hd hp h0 nonzero hu)
  have val (S : H) (y : Y) (hy : y ≠ p) : (R S).val y = S.val y :=
    spinPuncturedRestriction_off E p _ hy
  have iff (s : P) := boundedSpinPolePart_zero_iff_originalH0 E p d u μ A n hμ hd hp h0 nonzero hu s
  let f : H →ₗ[ℂ] K := R.codRestrict K (fun S=> (iff (R S)).2 ⟨S,fun y hy=>(val S y hy).symm⟩)
  apply LinearEquiv.ofBijective f
  constructor
  · intro S T eq
    let lift := originalH0ToAtlasSections E μ hμ A
    have lifts (S : H) (y : Y) : lift S y = S.val y := originalH0ToAtlasSections_value E μ hμ A S y
    let := A.fb
    let := A.vb
    let := A.ha
    have same : lift S = lift T := by
      apply spinHolomorphicSection_unique_off_point E p
      intro y hy
      rw [lifts,lifts,← val S y hy,← val T y hy]
      exact congrArg (fun a : K=>a.val.val y) eq
    apply Subtype.ext
    funext y
    exact (lifts S y).symm.trans ((congrArg (fun S'=> S' y) same).trans (lifts T y))
  · intro s
    obtain ⟨S,hS⟩ := (iff s.val).1 s.property
    refine ⟨S,Subtype.ext (Subtype.ext (funext (fun y => ?_)))⟩
    by_cases yp : y=p
    · subst y
      exact (spinPuncturedRestriction_at E p _).trans
        (((boundedPoleSpinSections_mem E μ A p d u n s.val).mp s.val.property).1.symm)
    · exact (val S y yp).trans (hS y yp)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinHolomorphicSection_unique_off_point
#print axioms TwoAxisHelicoid.Paper.spinPoleKernelOriginalEquiv
