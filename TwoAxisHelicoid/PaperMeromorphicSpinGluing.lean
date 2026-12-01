import TwoAxisHelicoid.PaperComplexLineRootExtension

/-! Global gluing of the local removable spin isomorphisms. Agreement on
one nonzero section on a dense regular set is sufficient: compatibility on
overlaps, at zeros, and at poles is proved rather than assumed. This lemma
is independent of the genus and of a global trivialization of the cotangent
bundle. Local meromorphic ratio existence is proved separately. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology
set_option maxHeartbeats 1800000
variable {B : Type*} [TopologicalSpace B]
variable (E F : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  [T2Space (Bundle.TotalSpace ℂ F)]

omit [∀ b,TopologicalSpace (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)]
  [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [T2Space (Bundle.TotalSpace ℂ F)] in
theorem complexLineLinearEquiv_eq_of_nonzero (b : B) (v : E b) (hv : v≠0)
    (k l : E b ≃ₗ[ℂ] F b) (he : k v=l v) : k=l := by
  ext w
  have hw := complexLineRootCoordinate_spec E b v hv w
  rw [← hw,map_smul,map_smul,he]

omit [VectorBundle ℂ ℂ F] in
theorem localComplexLineEquiv_glue (U : B → Set B)
    (hU : ∀ b,IsOpen (U b)) (hbU : ∀ b,b∈U b)
    (k : ∀ (_b : B) y,E y ≃ₗ[ℂ] F y)
    (hk : ∀ b,ContinuousOn (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,k b v.1 v.2⟩ : Bundle.TotalSpace ℂ F))
      ((Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → B) ⁻¹' U b))
    (hki : ∀ b,ContinuousOn (fun v : Bundle.TotalSpace ℂ F => (⟨v.1,(k b v.1).symm v.2⟩ : Bundle.TotalSpace ℂ E))
      ((Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ F → B) ⁻¹' U b))
    (D : Set B) (hD : Dense D) (S : ∀ b,E b) (T : ∀ b,F b)
    (hSn : ∀ b∈D,S b≠0)
    (hkS : ∀ b y,y∈U b → y∈D → k b y (S y)=T y) :
    ∃ K : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ y,∃ l : E y ≃ₗ[ℂ] F y,∀ v,K ⟨y,v⟩=⟨y,l v⟩) ∧
      ∀ b v,v.1∈U b → K v=⟨v.1,k b v.1 v.2⟩ := by
  let pE : Bundle.TotalSpace ℂ E → B := Bundle.TotalSpace.proj
  have hD' : Dense (pE ⁻¹' D) := hD.preimage (FiberBundle.isOpenMap_proj ℂ E)
  have he (b c : B) (y : B) (hyb : y∈U b) (hyc : y∈U c) : k b y=k c y := by
    let V := pE ⁻¹' (U b∩U c)
    have hV : IsOpen V := (hU b |>.inter (hU c)).preimage (FiberBundle.continuous_proj ℂ E)
    have heq : EqOn (fun v : Bundle.TotalSpace ℂ E => (⟨v.1,k b v.1 v.2⟩ : Bundle.TotalSpace ℂ F))
        (fun v => ⟨v.1,k c v.1 v.2⟩) (V∩pE ⁻¹' D) := by
      intro v hv
      have he' := complexLineLinearEquiv_eq_of_nonzero E F v.1 (S v.1) (hSn v.1 hv.2)
        (k b v.1) (k c v.1) ((hkS b v.1 hv.1.1 hv.2).trans (hkS c v.1 hv.1.2 hv.2).symm)
      change (⟨v.1,k b v.1 v.2⟩ : Bundle.TotalSpace ℂ F)=⟨v.1,k c v.1 v.2⟩
      rw [he']
    have heq' := heq.of_subset_closure ((hk b).mono (fun v (hv : v∈V) => hv.1))
      ((hk c).mono (fun v (hv : v∈V) => hv.2)) inter_subset_left (hD'.open_subset_closure_inter hV)
    ext v
    exact Bundle.TotalSpace.mk_injective y (heq' (show (⟨y,v⟩ : Bundle.TotalSpace ℂ E)∈V from ⟨hyb,hyc⟩))
  let G : Bundle.TotalSpace ℂ E ≃ Bundle.TotalSpace ℂ F := {
    toFun := fun v => ⟨v.1,k v.1 v.1 v.2⟩
    invFun := fun v => ⟨v.1,(k v.1 v.1).symm v.2⟩
    left_inv := by intro v;cases v;simp
    right_inv := by intro v;cases v;simp }
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro v
    have hO : IsOpen (pE ⁻¹' U v.1) := (hU v.1).preimage (FiberBundle.continuous_proj ℂ E)
    apply ((hk v.1 v (hbU v.1)).continuousAt (hO.mem_nhds (hbU v.1))).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds (hbU v.1)] with w hw
    change (⟨w.1,k w.1 w.1 w.2⟩ : Bundle.TotalSpace ℂ F)=⟨w.1,k v.1 w.1 w.2⟩
    rw [he w.1 v.1 w.1 (hbU w.1) hw]
  have hGi : Continuous G.symm := by
    rw [continuous_iff_continuousAt]
    intro v
    have hO : IsOpen ((Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ F → B) ⁻¹' U v.1) :=
      (hU v.1).preimage (FiberBundle.continuous_proj ℂ F)
    apply ((hki v.1 v (hbU v.1)).continuousAt (hO.mem_nhds (hbU v.1))).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds (hbU v.1)] with w hw
    change (⟨w.1,(k w.1 w.1).symm w.2⟩ : Bundle.TotalSpace ℂ E)=⟨w.1,(k v.1 w.1).symm w.2⟩
    rw [he w.1 v.1 w.1 (hbU w.1) hw]
  refine ⟨⟨G,hG,hGi⟩,fun y => ⟨k y y,fun _ => rfl⟩,?_⟩
  intro b v hv
  change (⟨v.1,k v.1 v.1 v.2⟩ : Bundle.TotalSpace ℂ F)=⟨v.1,k b v.1 v.2⟩
  rw [he v.1 b v.1 (hbU v.1) hv]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.localComplexLineEquiv_glue
