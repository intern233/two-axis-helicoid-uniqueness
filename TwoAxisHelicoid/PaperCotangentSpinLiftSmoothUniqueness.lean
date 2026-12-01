import TwoAxisHelicoid.PaperCotangentSpinLiftUniqueness
import TwoAxisHelicoid.PaperComplexLinePairSmooth

/-! Smooth uniqueness of the actual induced spin line over ANY surface,
with no change to either given bundle atlas and no meromorphic shortcut. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2400000
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable (E F : Y → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  [∀ b,Module ℝ (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)]
  [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]


variable (μ : ∀ b,E b → SurfaceCanonicalFiber b) (ν : ∀ b,F b → SurfaceCanonicalFiber b)
  (hμhom : ∀ b (a : ℂ) (v : E b),μ b (a • v)=a^2 • μ b v)
  (hμsurj : ∀ b,Function.Surjective (μ b))
  (hνhom : ∀ b (a : ℂ) (v : F b),ν b (a • v)=a^2 • ν b v)

omit [∀ b,IsScalarTower ℝ ℂ (E b)] [∀ b,IsScalarTower ℝ ℂ (F b)] in
include hμhom hμsurj hνhom in
theorem cotangent_spin_lift_smooth_isomorphism
    (S : Fin 2 → ∀ b,E b) (T : Fin 2 → ∀ b,F b)
    (hS : ∀ i,ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun b => (⟨b,S i b⟩ : Bundle.TotalSpace ℂ E)))
    (hT : ∀ i,ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun b => (⟨b,T i b⟩ : Bundle.TotalSpace ℂ F)))
    (hn : ∀ b,cotangentPairForm E μ b (fun i => S i b)≠0)
    (he : ∀ b,cotangentPairForm E μ b (fun i => S i b)=cotangentPairForm F ν b (fun i => T i b)) :
    ∃ K : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ b,∃ k : E b ≃ₗ[ℂ] F b,(∀ v,K ⟨b,v⟩=⟨b,k v⟩) ∧
        (∀ i,k (S i b)=T i b) ∧ ∀ v,ν b (k v)=μ b v) ∧
      ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ K ∧
      ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ K.symm := by
  have μ0 (b : Y) : μ b 0=0 := by
    apply complex_covector_eq_of_unit
    have h:=congrArg (fun f : SurfaceCanonicalFiber b => (show ℂ →L[ℂ] ℂ from f) 1) (hμhom b 0 0)
    change (show ℂ →L[ℂ] ℂ from μ b ((0:ℂ) • (0:_))) 1=(0:ℂ)^2*(show ℂ →L[ℂ] ℂ from μ b 0) 1 at h
    change (show ℂ →L[ℂ] ℂ from μ b 0) 1=0
    simpa using h
  have ν0 (b : Y) : ν b 0=0 := by
    apply complex_covector_eq_of_unit
    have h:=congrArg (fun f : SurfaceCanonicalFiber b => (show ℂ →L[ℂ] ℂ from f) 1) (hνhom b 0 0)
    change (show ℂ →L[ℂ] ℂ from ν b ((0:ℂ) • (0:_))) 1=(0:ℂ)^2*(show ℂ →L[ℂ] ℂ from ν b 0) 1 at h
    change (show ℂ →L[ℂ] ℂ from ν b 0) 1=0
    simpa using h
  have Sn (b : Y) : ∃ i,S i b≠0 := by
    by_contra h
    have z : ∀ i,S i b=0 := by simpa only [not_exists,not_not] using h
    apply hn b
    funext j
    apply complex_covector_eq_of_unit
    change (show ℂ →L[ℂ] ℂ from cotangentPairForm E μ b (fun i => S i b) j) 1=0
    fin_cases j <;> dsimp [cotangentPairForm]
    all_goals simp only [z,add_zero,sub_self,μ0]
    · rfl
    · change (I • (0:ℂ →L[ℂ] ℂ)) 1=0
      exact congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) (smul_zero (A:=ℂ →L[ℂ] ℂ) I : I • (0:ℂ →L[ℂ] ℂ)=0)
    · change ((1/2:ℂ) • (0:ℂ →L[ℂ] ℂ)) 1=0
      exact congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) (smul_zero (A:=ℂ →L[ℂ] ℂ) (1/2:ℂ) : (1/2:ℂ) • (0:ℂ →L[ℂ] ℂ)=0)
  have Tn (b : Y) : ∃ i,T i b≠0 := by
    by_contra h
    have z : ∀ i,T i b=0 := by simpa only [not_exists,not_not] using h
    apply hn b
    rw [he]
    funext j
    apply complex_covector_eq_of_unit
    change (show ℂ →L[ℂ] ℂ from cotangentPairForm F ν b (fun i => T i b) j) 1=0
    fin_cases j <;> dsimp [cotangentPairForm]
    all_goals simp only [z,add_zero,sub_self,ν0]
    · rfl
    · change (I • (0:ℂ →L[ℂ] ℂ)) 1=0
      exact congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) (smul_zero (A:=ℂ →L[ℂ] ℂ) I : I • (0:ℂ →L[ℂ] ℂ)=0)
    · change ((1/2:ℂ) • (0:ℂ →L[ℂ] ℂ)) 1=0
      exact congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) (smul_zero (A:=ℂ →L[ℂ] ℂ) (1/2:ℂ) : (1/2:ℂ) • (0:ℂ →L[ℂ] ℂ)=0)
  obtain ⟨K,hK⟩ := cotangent_spin_lift_line_isomorphism E F μ ν hμhom hμsurj hνhom S T
    (fun i => (hS i).continuous) (fun i => (hT i).continuous) hn he
  let k (b : Y) := (hK b).choose
  have hk (b : Y) := (hK b).choose_spec
  have eK : (K : Bundle.TotalSpace ℂ E → Bundle.TotalSpace ℂ F)=
      complexLineMapTotal E F (fun b => (k b).toLinearMap) := by
    funext v
    exact (hk v.1).1 v.2
  have eKi : (K.symm : Bundle.TotalSpace ℂ F → Bundle.TotalSpace ℂ E)=
      complexLineMapTotal F E (fun b => (k b).symm.toLinearMap) := by
    funext v
    apply K.injective
    rw [K.apply_symm_apply]
    change v=K ⟨v.1,(k v.1).symm v.2⟩
    rw [(hk v.1).1,(k v.1).apply_symm_apply]
  refine ⟨K,hK,?_,?_⟩
  · rw [eK]
    exact complexLineMapTotal_smooth_of_pair 𝓘(ℝ,ℂ) E F _ S T hS hT Sn
      (fun i b => (hk b).2.1 i)
  · rw [eKi]
    apply complexLineMapTotal_smooth_of_pair 𝓘(ℝ,ℂ) F E _ T S hT hS Tn
    intro i b
    apply (k b).injective
    change (k b) ((k b).symm (T i b))=(k b) (S i b)
    rw [(k b).apply_symm_apply]
    exact ((hk b).2.1 i).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.cotangent_spin_lift_smooth_isomorphism
