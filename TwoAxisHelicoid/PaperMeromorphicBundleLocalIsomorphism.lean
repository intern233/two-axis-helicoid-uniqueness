import TwoAxisHelicoid.PaperQuadraticLocalFrames

/-! The removable meromorphic ratio in actual local bundle frames on ANY
Riemann surface. The square map takes values in the actual target line. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2800000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [PreconnectedSpace Y]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (eW : W ≃L[ℂ] ℂ)
variable (E K : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
  [∀ b,TopologicalSpace (K b)] [∀ b,AddCommGroup (K b)] [∀ b,Module ℂ (K b)]
  [TopologicalSpace (Bundle.TotalSpace W K)] [FiberBundle W K] [VectorBundle ℂ W K]
  [ContMDiffVectorBundle ω W K 𝓘(ℂ)]
variable (μ : ∀ b,E b → K b)
  (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
    (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,μ v.1 v.2⟩ : Bundle.TotalSpace W K)))
  (hhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hsurj : ∀ b,Function.Surjective (μ b))

variable (F : Y → Type*)
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  [ContMDiffVectorBundle ω ℂ F 𝓘(ℂ)]
variable (ν : ∀ b,F b → K b)
  (hν : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,W)) ω
    (fun v : Bundle.TotalSpace ℂ F => (⟨v.1,ν v.1 v.2⟩ : Bundle.TotalSpace W K)))
  (hνhom : ∀ b (a : ℂ) (v : F b),ν b (a • v)=a^2 • ν b v)
  (hνsurj : ∀ b,Function.Surjective (ν b))

include hμ hhom hsurj hν hνhom hνsurj in
theorem meromorphicBundle_same_square_local_ratio
    (S : ∀ b,E b) (T : ∀ b,F b)
    (hS : MeromorphicNFBundleSection E S) (hT : MeromorphicNFBundleSection F T)
    (hne : S≠0) (hsquare : ∀ b,μ b (S b)=ν b (T b)) (q : Y) :
    ∃ A : Y → ℂ,A q≠0 ∧
      ∀ᶠ y in 𝓝 q,
        ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω A y ∧ A y≠0 ∧
        A y*((trivializationAt ℂ E q) ⟨y,S y⟩).2=((trivializationAt ℂ F q) ⟨y,T y⟩).2 ∧
        A y^2*quadraticLocalFrameCoefficient eW F K ν q y=quadraticLocalFrameCoefficient eW E K μ q y := by
  let c:=chartAt ℂ q
  let e:=trivializationAt ℂ E q
  let f:=trivializationAt ℂ F q
  let k:=trivializationAt W K q
  have qc : q∈c.source:=mem_chart_source ℂ q
  have qt:=c.map_source qc
  have qe : q∈e.baseSet:=mem_baseSet_trivializationAt ℂ E q
  have qf : q∈f.baseSet:=mem_baseSet_trivializationAt ℂ F q
  have qk : q∈k.baseSet:=mem_baseSet_trivializationAt W K q
  let u:=bundleSectionLocalCoefficient E S q q
  let v:=bundleSectionLocalCoefficient F T q q
  let p:=quadraticLocalFrameCoefficient eW E K μ q ∘ c.symm
  let r:=quadraticLocalFrameCoefficient eW F K ν q ∘ c.symm
  have hu : MeromorphicNFAt u (c q):=hS q q (c q) qt (by change c.symm (c q)∈e.baseSet;rw [c.left_inv qc];exact qe)
  have hv : MeromorphicNFAt v (c q):=hT q q (c q) qt (by change c.symm (c q)∈f.baseSet;rw [c.left_inv qc];exact qf)
  have hi:=contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) q) qt
  have hp : AnalyticAt ℂ p (c q) := by
    have h:=quadraticLocalFrameCoefficient_holomorphic eW E K μ hμ q q qe qk
    have h' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (quadraticLocalFrameCoefficient eW E K μ q) (c.symm (c q)) := by rwa [c.left_inv qc]
    exact (h'.comp (c q) hi).contDiffAt.analyticAt
  have hr : AnalyticAt ℂ r (c q) := by
    have h:=quadraticLocalFrameCoefficient_holomorphic eW F K ν hν q q qf qk
    have h' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (quadraticLocalFrameCoefficient eW F K ν q) (c.symm (c q)) := by rwa [c.left_inv qc]
    exact (h'.comp (c q) hi).contDiffAt.analyticAt
  have hpn : p (c q)≠0 := by
    dsimp only [p,Function.comp_apply]
    rw [c.left_inv qc]
    exact quadraticLocalFrameCoefficient_nonzero eW E K μ hhom hsurj q q qe qk
  have hrn : r (c q)≠0 := by
    dsimp only [r,Function.comp_apply]
    rw [c.left_inv qc]
    exact quadraticLocalFrameCoefficient_nonzero eW F K ν hνhom hνsurj q q qf qk
  have huord : meromorphicOrderAt u (c q)≠⊤:=meromorphicNFBundleSection_finite_order E S hS hne q
  have hinv : Tendsto c.symm (𝓝 (c q)) (𝓝 q):=by simpa only [c.left_inv qc] using (c.symm.continuousAt qt).tendsto
  have near : ∀ᶠ z in 𝓝 (c q),c.symm z∈e.baseSet ∧ c.symm z∈f.baseSet ∧ c.symm z∈k.baseSet :=
    hinv.eventually (inter_mem (e.open_baseSet.mem_nhds qe) (inter_mem (f.open_baseSet.mem_nhds qf) (k.open_baseSet.mem_nhds qk)))
  have sq : (fun z => u z^2*p z)=ᶠ[𝓝[≠] (c q)] fun z => v z^2*r z := by
    filter_upwards [near.filter_mono nhdsWithin_le_nhds] with z hz
    let y:=c.symm z
    have he:=quadraticLocalFrameCoefficient_factor eW E K μ hhom q y hz.1 hz.2.2 (S y)
    have hf:=quadraticLocalFrameCoefficient_factor eW F K ν hνhom q y hz.2.1 hz.2.2 (T y)
    change u z^2*p z=v z^2*r z
    exact he.symm.trans ((congrArg (fun w : K y => eW (k ⟨y,w⟩).2) (hsquare y)).trans hf)
  obtain ⟨a,ha,han,hasq,has,_⟩ := meromorphic_same_square_local_isomorphism hu.meromorphicAt hv.meromorphicAt hp hr hpn hrn huord sq
  have haf : MeromorphicNFAt (fun z => a z*u z) (c q):=(meromorphicNFAt_mul_iff_right ha han).mpr hu
  have has' : (fun z => a z*u z)=ᶠ[𝓝 (c q)] v :=
    (haf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hv).mp has
  let A:=a ∘ c
  refine ⟨A,han,?_⟩
  have allNear : ∀ᶠ z in 𝓝 (c q),AnalyticAt ℂ a z ∧ a z≠0 ∧ a z*u z=v z ∧ a z^2*r z=p z := by
    filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually_ne han,has',hasq] with z hz hn he hs using ⟨hz,hn,he,hs⟩
  filter_upwards [(c.continuousAt qc).eventually allNear,c.open_source.mem_nhds qc] with y hy yc
  refine ⟨hy.1.contDiffAt.contMDiffAt.comp y
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) q) yc),hy.2.1,?_,?_⟩
  · have hh:=hy.2.2.1
    change a (c y)*(e ⟨c.symm (c y),S (c.symm (c y))⟩).2=(f ⟨c.symm (c y),T (c.symm (c y))⟩).2 at hh
    rw [c.left_inv yc] at hh
    exact hh
  · change a (c y)^2*quadraticLocalFrameCoefficient eW F K ν q y=quadraticLocalFrameCoefficient eW E K μ q y
    simpa only [p,r,Function.comp_apply,c.left_inv yc] using hy.2.2.2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphicBundle_same_square_local_ratio
