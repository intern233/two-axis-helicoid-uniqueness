import TwoAxisHelicoid.PaperMeromorphicLocalFrames
import TwoAxisHelicoid.CompactIsolatedPoles
import Mathlib.Analysis.Analytic.Order
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! The divisor of zeros and local division by a genuine holomorphic section of any
holomorphic line bundle on a compact connected Riemann surface. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1400000

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

theorem holomorphicSectionCoefficient_analytic
    (S : ContMDiffSection 𝓘(ℂ) ℂ ω E) (p q : Y) (z : ℂ)
    (hz : z∈(chartAt ℂ p).target)
    (hq : (chartAt ℂ p).symm z∈(trivializationAt ℂ E q).baseSet) :
    AnalyticAt ℂ (bundleSectionLocalCoefficient E S p q) z := by
  let c := chartAt ℂ p
  let e := trivializationAt ℂ E q
  have hi := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) hz
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun y=>(e ⟨y,S y⟩).2) (c.symm z) :=
    (((e.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
      (e.open_source.mem_nhds (e.mem_source.mpr hq))).comp (c.symm z) (S.contMDiff _)).snd
  exact (hc.comp z hi).contDiffAt.analyticAt

theorem holomorphicSectionCoefficient_self
    (S : ContMDiffSection 𝓘(ℂ) ℂ ω E) (p : Y) :
    AnalyticAt ℂ (bundleSectionLocalCoefficient E S p p) (chartAt ℂ p p) := by
  have ps := mem_chart_source ℂ p
  apply holomorphicSectionCoefficient_analytic E S p p _ ((chartAt ℂ p).map_source ps)
  rw [(chartAt ℂ p).left_inv ps]
  exact mem_baseSet_trivializationAt ℂ E p

theorem holomorphicSectionCoefficient_order_ne_top [PreconnectedSpace Y]
    (S : ContMDiffSection 𝓘(ℂ) ℂ ω E) (hs : S≠0) (p : Y) :
    analyticOrderAt (bundleSectionLocalCoefficient E S p p) (chartAt ℂ p p)≠⊤ := by
  have nf : MeromorphicNFBundleSection E S := fun q r z ht he =>
    (holomorphicSectionCoefficient_analytic E S q r z ht he).meromorphicNFAt
  have hn : (S : ∀ x,E x)≠0 := fun eq=>hs (ContMDiffSection.ext (fun x=>congrFun eq x))
  intro ho
  exact meromorphicNFBundleSection_finite_order E S nf hn p (meromorphicOrderAt_eq_top_iff.mpr
    ((analyticOrderAt_eq_top.mp ho).filter_mono nhdsWithin_le_nhds))

/-- A nonzero original holomorphic section on a compact connected surface has finite zero set. -/
theorem holomorphicLineSection_finite_zeros [PreconnectedSpace Y] [CompactSpace Y]
    (S : ContMDiffSection 𝓘(ℂ) ℂ ω E) (hs : S≠0) : {p : Y | S p=0}.Finite := by
  apply finite_of_locally_isolated_poles
  intro p
  let c := chartAt ℂ p
  let e := trivializationAt ℂ E p
  let f := bundleSectionLocalCoefficient E S p p
  have ps : p∈c.source := mem_chart_source ℂ p
  have pe : p∈e.baseSet := mem_baseSet_trivializationAt ℂ E p
  have nf : MeromorphicNFBundleSection E S := fun q r z ht he =>
    (holomorphicSectionCoefficient_analytic E S q r z ht he).meromorphicNFAt
  have hn : (S : ∀ x,E x)≠0 := fun eq=>hs (ContMDiffSection.ext (fun x=>congrFun eq x))
  have iso := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (holomorphicSectionCoefficient_self E S p).meromorphicAt).mp
      (meromorphicNFBundleSection_finite_order E S nf hn p)
  rw [eventually_nhdsWithin_iff] at iso
  have near : ∀ᶠ x in 𝓝 p,S x=0 → x=p := by
    filter_upwards [(c.continuousAt ps).eventually iso,c.open_source.mem_nhds ps,e.open_baseSet.mem_nhds pe] with x hx xc xe
    intro zx
    by_contra ne
    exact hx (fun eq=>ne (c.injOn xc ps eq)) ((bundleSectionLocalCoefficient_zero_iff E S p p x xc xe).mpr zx)
  obtain ⟨U,hU,op,hp⟩ := mem_nhds_iff.mp near
  exact ⟨U,op,hp,fun x hx hxS=>hU hx hxS⟩

/-- The jet bound at a divisor point constructs a genuine local holomorphic scalar quotient,
including its value at the zero of the denominator. -/
theorem analytic_local_division_by_jets (f g : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (hn : analyticOrderAt f z≠⊤)
    (hj : ∀ i<analyticOrderNatAt f z,iteratedDeriv i g z=0) :
    ∃ h : ℂ → ℂ,AnalyticAt ℂ h z ∧ ∀ᶠ w in 𝓝 z,g w=h w*f w := by
  let m := analyticOrderNatAt f z
  obtain ⟨F,hF,nF,ef⟩ := hf.analyticOrderAt_ne_top.mp hn
  obtain ⟨G,hG,eg⟩ := (natCast_le_analyticOrderAt hg (n:=m)).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mpr hj)
  refine ⟨fun w=>G w/F w,hG.div hF nF,?_⟩
  filter_upwards [ef,eg,hF.continuousAt.eventually_ne nF] with w wf wg wF
  rw [wf,wg]
  change (w-z)^m*G w=G w/F w*((w-z)^m*F w)
  field_simp

end TwoAxisHelicoid.Paper
