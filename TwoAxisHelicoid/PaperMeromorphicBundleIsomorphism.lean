import TwoAxisHelicoid.PaperMeromorphicBundleLocalIsomorphism
import TwoAxisHelicoid.PaperLocalFrameLineEquivalence

/-! Global same-square uniqueness for genuine meromorphic sections of
arbitrary holomorphic quadratic line bundles on any connected Riemann
surface. All zeros and poles are included in the resulting isomorphism. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 3400000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [PreconnectedSpace Y] [T2Space Y]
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

include eW hμ hhom hsurj hν hνhom hνsurj in
theorem meromorphicBundle_same_square_holomorphic_isomorphism
    (S : ∀ b,E b) (T : ∀ b,F b)
    (hS : MeromorphicNFBundleSection E S) (hT : MeromorphicNFBundleSection F T)
    (hne : S≠0) (hsquare : ∀ b,μ b (S b)=ν b (T b)) :
    ∃ G : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ y,∃ g : E y ≃ₗ[ℂ] F y,∀ v,G ⟨y,v⟩=⟨y,g v⟩) ∧
      (∀ v : Bundle.TotalSpace ℂ E,
        (⟨(G v).1,ν (G v).1 (G v).2⟩ : Bundle.TotalSpace W K)=⟨v.1,μ v.1 v.2⟩) ∧
      ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G ∧
      ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω G.symm := by
  classical
  let : T2Space (Bundle.TotalSpace ℂ F) := by
    rw [t2Space_iff_disjoint_nhds]
    intro x y hne
    by_cases hb : x.1=y.1
    · let e:=trivializationAt ℂ F x.1
      have hx : x∈e.source:=by
        rw [e.mem_source]
        exact mem_baseSet_trivializationAt ℂ F x.1
      have hy : y∈e.source:=by
        rw [e.mem_source,← hb]
        exact mem_baseSet_trivializationAt ℂ F x.1
      have hn : e x≠e y:=fun h=>hne (e.injOn hx hy h)
      exact (e.continuousAt hx).tendsto.disjoint (disjoint_nhds_nhds.mpr hn)
        (e.continuousAt hy).tendsto
    · exact (FiberBundle.continuous_proj ℂ F).continuousAt.tendsto.disjoint
        (disjoint_nhds_nhds.mpr hb) (FiberBundle.continuous_proj ℂ F).continuousAt.tendsto
  choose A _ hA using fun q => meromorphicBundle_same_square_local_ratio eW E K μ hμ hhom hsurj
    F ν hν hνhom hνsurj S T hS hT hne hsquare q
  have near (q : Y) : ∀ᶠ y in 𝓝 q,
      y∈(trivializationAt ℂ E q).baseSet ∧ y∈(trivializationAt ℂ F q).baseSet ∧
      y∈(trivializationAt W K q).baseSet ∧
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (A q) y ∧ A q y≠0 ∧
      A q y*((trivializationAt ℂ E q) ⟨y,S y⟩).2=((trivializationAt ℂ F q) ⟨y,T y⟩).2 ∧
      A q y^2*quadraticLocalFrameCoefficient eW F K ν q y=quadraticLocalFrameCoefficient eW E K μ q y := by
    filter_upwards [(hA q),(trivializationAt ℂ E q).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ E q),
      (trivializationAt ℂ F q).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ F q),
      (trivializationAt W K q).open_baseSet.mem_nhds (mem_baseSet_trivializationAt W K q)] with y ha he hf hk
    exact ⟨he,hf,hk,ha⟩
  choose U hUsub hU hq using fun q => mem_nhds_iff.mp (near q)
  have hEU (q : Y) : U q⊆(trivializationAt ℂ E q).baseSet:=fun _ hy=>(hUsub q hy).1
  have hFU (q : Y) : U q⊆(trivializationAt ℂ F q).baseSet:=fun _ hy=>(hUsub q hy).2.1
  have hKU (q : Y) : U q⊆(trivializationAt W K q).baseSet:=fun _ hy=>(hUsub q hy).2.2.1
  have hAn (q y : Y) (hy : y∈U q) : A q y≠0:=(hUsub q hy).2.2.2.2.1
  have hAH (q y : Y) (hy : y∈U q) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (A q) y:=(hUsub q hy).2.2.2.1
  let k (q y : Y):=localFrameLineEquiv E F q (U q) (A q) (hEU q) (hFU q) (hAn q) y
  have kh (q : Y) : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun v : Bundle.TotalSpace ℂ E=>(⟨v.1,k q v.1 v.2⟩ : Bundle.TotalSpace ℂ F)) (Bundle.TotalSpace.proj ⁻¹' U q) :=
    localFrameLineEquiv_holomorphic E F q (U q) (A q) (hEU q) (hFU q) (hAn q) (hU q) (hAH q)
  have kih (q : Y) : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun v : Bundle.TotalSpace ℂ F=>(⟨v.1,(k q v.1).symm v.2⟩ : Bundle.TotalSpace ℂ E)) (Bundle.TotalSpace.proj ⁻¹' U q) :=
    localFrameLineEquiv_inverse_holomorphic E F q (U q) (A q) (hEU q) (hFU q) (hAn q) (hU q) (hAH q)
  have kcoord (q y : Y) (hy : y∈U q) (v : E y) :
      ((trivializationAt ℂ F q) ⟨y,k q y v⟩).2=A q y*((trivializationAt ℂ E q) ⟨y,v⟩).2 := by
    rw [localFrameLineEquiv_apply E F q (U q) (A q) (hEU q) (hFU q) (hAn q) y hy]
    exact ((trivializationAt ℂ F q).continuousLinearEquivAt ℂ y (hFU q hy)).apply_symm_apply _
  have kS (q y : Y) (hy : y∈U q) : k q y (S y)=T y := by
    apply ((trivializationAt ℂ F q).continuousLinearEquivAt ℂ y (hFU q hy)).injective
    change ((trivializationAt ℂ F q) ⟨y,k q y (S y)⟩).2=((trivializationAt ℂ F q) ⟨y,T y⟩).2
    rw [kcoord q y hy]
    exact (hUsub q hy).2.2.2.2.2.1
  have kμ (q y : Y) (hy : y∈U q) (v : E y) : ν y (k q y v)=μ y v := by
    let C:=(trivializationAt W K q).continuousLinearEquivAt ℂ y (hKU q hy)
    apply C.injective
    apply eW.injective
    change eW ((trivializationAt W K q) ⟨y,ν y (k q y v)⟩).2=eW ((trivializationAt W K q) ⟨y,μ y v⟩).2
    rw [quadraticLocalFrameCoefficient_factor eW F K ν hνhom q y (hFU q hy) (hKU q hy),
      quadraticLocalFrameCoefficient_factor eW E K μ hhom q y (hEU q hy) (hKU q hy),kcoord q y hy,
      ← (hUsub q hy).2.2.2.2.2.2]
    ring
  obtain ⟨G,hG,hagree⟩ := localComplexLineEquiv_glue E F U hU hq k
    (fun q=>(kh q).continuousOn) (fun q=>(kih q).continuousOn)
    {y : Y | S y≠0} (meromorphicNFBundleSection_dense_nonzero E S hS hne) S T
    (fun _ h=>h) (fun q y hy _=>kS q y hy)
  have hiagree (q : Y) (v : Bundle.TotalSpace ℂ F) (hv : v.1∈U q) :
      G.symm v=⟨v.1,(k q v.1).symm v.2⟩ := by
    apply G.injective
    rw [G.apply_symm_apply,hagree q _ hv,(k q v.1).apply_symm_apply]
  refine ⟨G,hG,?_,?_,?_⟩
  · intro v
    rw [hagree v.1 v (hq v.1)]
    exact congrArg (fun z : K v.1=>(⟨v.1,z⟩ : Bundle.TotalSpace W K)) (kμ v.1 v.1 (hq v.1) v.2)
  · intro v
    have op : IsOpen (Bundle.TotalSpace.proj ⁻¹' U v.1 : Set (Bundle.TotalSpace ℂ E)):=
      (hU v.1).preimage (FiberBundle.continuous_proj ℂ E)
    apply ((kh v.1 v (hq v.1)).contMDiffAt (op.mem_nhds (hq v.1))).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds (hq v.1)] with w hw
    exact hagree v.1 w hw
  · intro v
    have op : IsOpen (Bundle.TotalSpace.proj ⁻¹' U v.1 : Set (Bundle.TotalSpace ℂ F)):=
      (hU v.1).preimage (FiberBundle.continuous_proj ℂ F)
    apply ((kih v.1 v (hq v.1)).contMDiffAt (op.mem_nhds (hq v.1))).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds (hq v.1)] with w hw
    exact hiagree v.1 w hw

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.meromorphicBundle_same_square_holomorphic_isomorphism
