import TwoAxisHelicoid.PaperSpinFamilyJetPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Bundle
open scoped Topology ContDiff Manifold

variable {Y I : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable (E : Y → Type*) [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)] [∀ x,Module ℂ (E x)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]

/-- Local choices on an actual curve and line bundle. The marked patch is the
only one containing the marked point. Fiber coordinates are linear and their
unit vectors are holomorphic in the given atlas of the original bundle. -/
structure OriginalSpinPoleCharts (p : Y) (I : Type*) where
  mark : I
  chart : I → OpenPartialHomeomorph Y ℂ
  maximal : ∀ i,chart i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y
  cover : ∀ x,∃ i,x∈(chart i).source
  center : p∈(chart mark).source
  origin : chart mark p=0
  avoid : ∀ i,i≠mark → p∉(chart i).source
  scalar : ∀ _i : I,∀ x,E x ≃ₗ[ℂ] ℂ
  frameHolomorphic : ∀ i x,x∈(chart i).source →
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,(scalar i y).symm 1⟩ : TotalSpace ℂ E)) x

variable {E} {p : Y} (B : OriginalSpinPoleCharts E p I)

def OriginalSpinPoleCharts.frame (i : I) (x : Y) : E x := (B.scalar i x).symm 1

theorem OriginalSpinPoleCharts.frame_read (i : I) (x : Y) : B.scalar i x (B.frame i x)=1 :=
  (B.scalar i x).apply_symm_apply 1

theorem OriginalSpinPoleCharts.recover (i : I) (x : Y) (v : E x) : (B.scalar i x v) • B.frame i x=v := by
  apply (B.scalar i x).injective
  rw [map_smul,B.frame_read,smul_eq_mul,mul_one]

/-- Coordinates of a holomorphic section are genuinely holomorphic, obtained
by taking a quotient in a bundle trivialization of the original line. -/
theorem OriginalSpinPoleCharts.read_analytic [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (i : I) (s : ∀ x,E x) (z : ℂ) (hz : z∈(B.chart i).target)
    (hs : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,s x⟩ : TotalSpace ℂ E)) ((B.chart i).symm z)) :
    AnalyticAt ℂ (fun w=>B.scalar i ((B.chart i).symm w) (s ((B.chart i).symm w))) z := by
  let d := B.chart i
  let x := d.symm z
  let e := trivializationAt ℂ E x
  let raw (S : ∀ y,E y) (w : ℂ) := (e ⟨d.symm w,S (d.symm w)⟩).2
  have ep : x∈e.baseSet := mem_baseSet_trivializationAt ℂ E x
  have ana (S : ∀ y,E y) (h : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,S y⟩ : TotalSpace ℂ E)) x) :
      AnalyticAt ℂ (raw S) z := (((e.contMDiffAt_section_iff ep).1 h).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas (B.maximal i) hz)).contDiffAt.analyticAt
  have nf : B.frame i x≠0 := by
    intro zero
    have k := B.frame_read i x
    rw [zero,map_zero] at k
    exact zero_ne_one k
  have nz : raw (B.frame i) z≠0 := by
    intro zero
    exact nf ((e.linearEquivAt ℂ x ep).injective (zero.trans (map_zero _).symm))
  have frame := ana (B.frame i) (B.frameHolomorphic i x (d.map_target hz))
  apply ((ana s hs).div frame nz).congr
  filter_upwards [(d.continuousAt_symm hz).eventually (e.open_baseSet.mem_nhds ep),frame.continuousAt.eventually_ne nz] with w ew nw
  have eq := congrArg (e.linearEquivAt ℂ (d.symm w) ew) (B.recover i (d.symm w) (s (d.symm w)))
  rw [map_smul,smul_eq_mul] at eq
  change B.scalar i (d.symm w) (s (d.symm w)) * raw (B.frame i) w=raw s w at eq
  exact ((eq_div_iff nw).mpr eq).symm

/-- A genuine section written in a holomorphic curve chart and line frame has
the original holomorphic bundle regularity. -/
theorem OriginalSpinPoleCharts.write_analytic [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (i : I) (x : Y) (hx : x∈(B.chart i).source) (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f (B.chart i x)) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun y=>(⟨y,f (B.chart i y) • B.frame i y⟩ : TotalSpace ℂ E)) x := by
  exact (hf.contDiffAt.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas (B.maximal i) hx)).smul_section (B.frameHolomorphic i x hx)

def OriginalSpinPoleCharts.power (n : ℕ) (i : I) (z : ℂ) : ℂ := by
  classical
  exact if i=B.mark then z^n else 1

theorem OriginalSpinPoleCharts.power_holomorphic (n : ℕ) (i : I) (z : ℂ) : AnalyticAt ℂ (B.power n i) z := by
  classical
  by_cases h : i=B.mark
  · change AnalyticAt ℂ (fun z=>if i=B.mark then z^n else 1) z
    simp only [h,ite_true]
    fun_prop
  · change AnalyticAt ℂ (fun z=>if i=B.mark then z^n else 1) z
    simp only [h,ite_false]
    exact analyticAt_const

theorem OriginalSpinPoleCharts.power_nz (n : ℕ) (i : I) (x : Y) (hx : x∈(B.chart i).source) (away : x≠p) :
    B.power n i (B.chart i x) ≠ 0 := by
  classical
  by_cases eq : i=B.mark
  · subst i
    simp only [OriginalSpinPoleCharts.power,ite_true]
    exact pow_ne_zero _ (fun z=>away ((B.chart B.mark).injOn hx B.center (z.trans B.origin.symm)))
  · simp [OriginalSpinPoleCharts.power,eq]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.OriginalSpinPoleCharts.read_analytic
#print axioms TwoAxisHelicoid.Paper.OriginalSpinPoleCharts.write_analytic
#print axioms TwoAxisHelicoid.Paper.OriginalSpinPoleCharts.power_nz

