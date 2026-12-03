import TwoAxisHelicoid.PaperHolomorphicSectionDivisorJets

/-! Divisor domination for the original holomorphic sections of an arbitrary line bundle.
Local quotients, including at zeros, glue uniquely; compactness forces a scalar multiple. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1400000

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable [PreconnectedSpace Y]

private theorem holomorphicLineSection_local_quotient
    (S T : ContMDiffSection 𝓘(ℂ) ℂ ω E) (hs : S≠0) (p : Y)
    (j : ∀ i<analyticOrderNatAt (bundleSectionLocalCoefficient E S p p) (chartAt ℂ p p),
      iteratedDeriv i (bundleSectionLocalCoefficient E T p p) (chartAt ℂ p p)=0) :
    ∃ H : Y → ℂ,∀ᶠ y in 𝓝 p,ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω H y ∧ T y=H y • S y := by
  let c := chartAt ℂ p
  let e := trivializationAt ℂ E p
  let f := bundleSectionLocalCoefficient E S p p
  let g := bundleSectionLocalCoefficient E T p p
  have ps : p∈c.source := mem_chart_source ℂ p
  have pe : p∈e.baseSet := mem_baseSet_trivializationAt ℂ E p
  obtain ⟨h,hh,he⟩ := analytic_local_division_by_jets f g (c p)
    (holomorphicSectionCoefficient_self E S p) (holomorphicSectionCoefficient_self E T p)
    (holomorphicSectionCoefficient_order_ne_top E S hs p) j
  refine ⟨h ∘ c,?_⟩
  filter_upwards [c.open_source.mem_nhds ps,e.open_baseSet.mem_nhds pe,
    (c.continuousAt ps).eventually (hh.eventually_analyticAt.and he)] with y yc ye hy
  refine ⟨hy.1.contDiffAt.contMDiffAt.comp y
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) yc),?_⟩
  let A := e.continuousLinearEquivAt ℂ y ye
  apply A.injective
  rw [map_smul]
  have eq:=hy.2
  change (e ⟨c.symm (c y),T (c.symm (c y))⟩).2=h (c y)*(e ⟨c.symm (c y),S (c.symm (c y))⟩).2 at eq
  rwa [c.left_inv yc] at eq

/-- If the jets of T vanish to the zero multiplicities of S everywhere, the original sections
differ by a single global scalar. The scalar at each divisor point is recovered by continuity
from its actual value away from the divisor. -/
theorem holomorphicLineSection_scalar_of_dominated_divisor [CompactSpace Y]
    (S T : ContMDiffSection 𝓘(ℂ) ℂ ω E) (hs : S≠0)
    (j : ∀ (p : Y) (i : ℕ),i<analyticOrderNatAt (bundleSectionLocalCoefficient E S p p) (chartAt ℂ p p) →
      iteratedDeriv i (bundleSectionLocalCoefficient E T p p) (chartAt ℂ p p)=0) :
    ∃ a : ℂ,T=a • S := by
  classical
  choose H hH using fun p=>holomorphicLineSection_local_quotient E S T hs p (j p)
  let div := fun y=>H y y
  let U := {y : Y | S y≠0}
  have nf : MeromorphicNFBundleSection E S := fun q r z ht he =>
    (holomorphicSectionCoefficient_analytic E S q r z ht he).meromorphicNFAt
  have hn : (S : ∀ x,E x)≠0 := fun eq=>hs (ContMDiffSection.ext (fun x=>congrFun eq x))
  have den : Dense U := meromorphicNFBundleSection_dense_nonzero E S nf hn
  have holo : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω div := by
    intro x
    apply (hH x).self_of_nhds.1.congr_of_eventuallyEq
    filter_upwards [(hH x).eventually_nhds] with y hy
    haveI : (𝓝[U] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (den y)
    apply tendsto_nhds_unique_of_eventuallyEq (l:=𝓝[U] y)
      (hH y).self_of_nhds.1.continuousAt.continuousWithinAt
      hy.self_of_nhds.1.continuousAt.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin,(hH y).filter_mono nhdsWithin_le_nhds,
      hy.filter_mono nhdsWithin_le_nhds] with z zn hz hz'
    exact smul_left_injective ℂ zn (hz.2.symm.trans hz'.2)
  obtain ⟨a,eq⟩ := (holo.mdifferentiable (by simp)).exists_eq_const_of_compactSpace
  refine ⟨a,ContMDiffSection.ext (fun y=>?_)⟩
  exact (hH y).self_of_nhds.2.trans (congrArg (fun r : ℂ=>r • S y) (congrFun eq y))

end TwoAxisHelicoid.Paper
