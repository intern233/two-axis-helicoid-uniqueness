import TwoAxisHelicoid.PaperQuadraticLocalFrames

/-! Definition 8.1(3), meromorphic sections in actual local holomorphic
frames. The statements use the original total-space atlas. Poles are
represented by the normalized germs used by mathlib. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2000000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

/-- Changing from a genuine nonvanishing holomorphic section to a bundle
chart preserves precisely meromorphicity of the scalar coefficient. -/
theorem meromorphic_local_holomorphic_frame_iff
    (S R : ∀ y,E y) (p q : Y)
    (hq : p∈(trivializationAt ℂ E q).baseSet)
    (hR : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun y=>(⟨y,R y⟩:Bundle.TotalSpace ℂ E)) p)
    (hRn : R p≠0) (f : ℂ → ℂ)
    (rep : ∀ᶠ y in 𝓝 p,S y=f (chartAt ℂ p y) • R y) :
    MeromorphicNFAt (bundleSectionLocalCoefficient E S p q) (chartAt ℂ p p) ↔
      MeromorphicNFAt f (chartAt ℂ p p) := by
  let c:=chartAt ℂ p
  let e:=trivializationAt ℂ E q
  let r:=bundleSectionLocalCoefficient E R p q
  have ps:p∈c.source:=mem_chart_source ℂ p
  have pt:=c.map_source ps
  have hi:=contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) p) pt
  have hc:ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun y=>(e ⟨y,R y⟩).2) p:=
    (((e.contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)).contMDiffAt
      (e.open_source.mem_nhds (e.mem_source.mpr hq))).comp p hR).snd
  have ra:AnalyticAt ℂ r (c p):=by
    have hc':ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
        (fun y=>(e ⟨y,R y⟩).2) (c.symm (c p)):=by rwa [c.left_inv ps]
    exact (hc'.comp (c p) hi).contDiffAt.analyticAt
  have rn:r (c p)≠0:=by
    exact fun h=>hRn ((bundleSectionLocalCoefficient_zero_iff E R p q p ps hq).mp h)
  have ht:Tendsto c.symm (𝓝 (c p)) (𝓝 p):=by
    simpa only [c.left_inv ps] using (c.symm.continuousAt pt).tendsto
  have eq:bundleSectionLocalCoefficient E S p q=ᶠ[𝓝 (c p)] f*r:=by
    filter_upwards [ht.eventually rep,ht.eventually (e.open_baseSet.mem_nhds hq),
      c.open_target.mem_nhds pt] with z hz he hzT
    change (e ⟨c.symm z,S (c.symm z)⟩).2=f z*(e ⟨c.symm z,R (c.symm z)⟩).2
    rw [hz,c.right_inv hzT,(e.linear ℂ he).map_smul]
    rfl
  exact (meromorphicNFAt_congr eq).trans (meromorphicNFAt_mul_iff_left ra rn)

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- Every meromorphic bundle section has the literal representation in
Definition 8.1(3), with a genuine holomorphic nonzero local frame. -/
theorem meromorphic_bundle_section_local_representation
    (S : ∀ y,E y) (hS : MeromorphicNFBundleSection E S) (p : Y) :
    ∃ (R : ∀ y,E y) (f : ℂ → ℂ),
      MeromorphicNFAt f (chartAt ℂ p p) ∧
      ∀ᶠ y in 𝓝 p,
        ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
          (fun b=>(⟨b,R b⟩:Bundle.TotalSpace ℂ E)) y ∧
        R y≠0 ∧ S y=f (chartAt ℂ p y) • R y := by
  let c:=chartAt ℂ p
  let e:=trivializationAt ℂ E p
  have ps:p∈c.source:=mem_chart_source ℂ p
  have pe:p∈e.baseSet:=mem_baseSet_trivializationAt ℂ E p
  refine ⟨bundleUnitFrame E p,bundleSectionLocalCoefficient E S p p,?_,?_⟩
  · exact hS p p (c p) (c.map_source ps)
      (by change c.symm (c p)∈e.baseSet;rw [c.left_inv ps];exact pe)
  · filter_upwards [c.open_source.mem_nhds ps,e.open_baseSet.mem_nhds pe] with y hy he
    refine ⟨bundleUnitFrame_holomorphic E p y he,bundleUnitFrame_nonzero E p y he,?_⟩
    change S y=(e ⟨c.symm (c y),S (c.symm (c y))⟩).2 • e.symm y 1
    rw [c.left_inv hy]
    let A:=e.continuousLinearEquivAt ℂ y he
    apply A.injective
    rw [map_smul]
    change A (S y)=(e ⟨y,S y⟩).2*A (A.symm 1)
    rw [A.apply_symm_apply,mul_one]
    rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphic_local_holomorphic_frame_iff
#print axioms TwoAxisHelicoid.Paper.meromorphic_bundle_section_local_representation
