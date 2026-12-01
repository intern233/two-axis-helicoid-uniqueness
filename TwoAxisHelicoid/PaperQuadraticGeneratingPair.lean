import TwoAxisHelicoid.PaperComplexLinePairContinuity

/-! A nonvanishing generating pair determines an actual quadratic complex
line bundle up to square-preserving isomorphism. This is the algebraic and
topological uniqueness behind the paper's induced spin line. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology
set_option maxHeartbeats 2400000
variable {B : Type*} [TopologicalSpace B]
variable (E F : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
variable (Q : Bundle.TotalSpace ℂ E → ℂ)
  (hQhom : ∀ b a (v : E b),Q ⟨b,a • v⟩=a^2*Q ⟨b,v⟩)
  (hQsurj : ∀ b,Function.Surjective (fun v : E b => Q ⟨b,v⟩))
variable (P : Bundle.TotalSpace ℂ F → ℂ)
  (hPhom : ∀ b a (v : F b),P ⟨b,a • v⟩=a^2*P ⟨b,v⟩)
  (hPsurj : ∀ b,Function.Surjective (fun v : F b => P ⟨b,v⟩))

include hQhom hQsurj in
theorem quadraticLine_value_ne_zero (b : B) (v : E b) (hv : v≠0) : Q ⟨b,v⟩≠0 := by
  intro h
  have he := quadraticLine_same_square E Q hQhom hQsurj b v 0
    (h.trans (quadraticLine_zero E Q hQhom b).symm)
  rcases he with he | he
  · exact hv he
  · exact hv (by simpa using he)

include hQhom in
theorem quadraticLine_coordinate_cross (b : B) (u : E b) (hu : u≠0) (v : E b) :
    Q ⟨b,u+v⟩-Q ⟨b,u-v⟩=4*complexLineRootCoordinate E b u hu v*Q ⟨b,u⟩ := by
  let x := complexLineRootCoordinate E b u hu v
  have hx : x • u=v := complexLineRootCoordinate_spec E b u hu v
  have plus : u+v=(1+x) • u := by rw [add_smul,one_smul,hx]
  have minus : u-v=(1-x) • u := by rw [sub_smul,one_smul,hx]
  rw [plus,minus,hQhom,hQhom]
  ring

include hQhom hQsurj hPhom in
theorem quadraticLine_pair_fiber_equiv (b : B) (S : Fin 2 → E b) (T : Fin 2 → F b)
    (hn : ∃ i,S i≠0)
    (hsq : ∀ i,Q ⟨b,S i⟩=P ⟨b,T i⟩)
    (hcross : ∀ i j,Q ⟨b,S i+S j⟩-Q ⟨b,S i-S j⟩=
      P ⟨b,T i+T j⟩-P ⟨b,T i-T j⟩) :
    ∃ k : E b ≃ₗ[ℂ] F b,(∀ i,k (S i)=T i) ∧ ∀ v,P ⟨b,k v⟩=Q ⟨b,v⟩ := by
  obtain ⟨i,hi⟩ := hn
  have hQi := quadraticLine_value_ne_zero E Q hQhom hQsurj b (S i) hi
  have hTi : T i≠0 := by
    intro hz
    have h := hsq i
    rw [hz,quadraticLine_zero F P hPhom] at h
    exact hQi h
  let k := complexLineRootEquiv E F b (S i) hi (T i) hTi
  refine ⟨k,?_,?_⟩
  · intro j
    have cross := hcross i j
    rw [quadraticLine_coordinate_cross E Q hQhom b (S i) hi,
      quadraticLine_coordinate_cross F P hPhom b (T i) hTi,← hsq i] at cross
    have eq : complexLineRootCoordinate E b (S i) hi (S j)=
        complexLineRootCoordinate F b (T i) hTi (T j) := by
      apply mul_right_cancel₀ hQi
      linear_combination cross/4
    change complexLineRootCoordinate E b (S i) hi (S j) • T i=T j
    rw [eq]
    exact complexLineRootCoordinate_spec F b (T i) hTi (T j)
  · intro v
    change P ⟨b,complexLineRootCoordinate E b (S i) hi v • T i⟩=Q ⟨b,v⟩
    rw [hPhom,← hsq i,← hQhom,complexLineRootCoordinate_spec]

include hQhom hQsurj hPhom in
theorem quadraticLine_generating_pair_isomorphism
    (S : Fin 2 → ∀ b,E b) (T : Fin 2 → ∀ b,F b)
    (hS : ∀ i,Continuous (fun b => (⟨b,S i b⟩ : Bundle.TotalSpace ℂ E)))
    (hT : ∀ i,Continuous (fun b => (⟨b,T i b⟩ : Bundle.TotalSpace ℂ F)))
    (hn : ∀ b,∃ i,S i b≠0)
    (hsq : ∀ b i,Q ⟨b,S i b⟩=P ⟨b,T i b⟩)
    (hcross : ∀ b i j,Q ⟨b,S i b+S j b⟩-Q ⟨b,S i b-S j b⟩=
      P ⟨b,T i b+T j b⟩-P ⟨b,T i b-T j b⟩) :
    ∃ K : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ b,∃ k : E b ≃ₗ[ℂ] F b,(∀ v,K ⟨b,v⟩=⟨b,k v⟩) ∧ ∀ i,k (S i b)=T i b) ∧
      ∀ v,P (K v)=Q v := by
  classical
  have he := fun b => quadraticLine_pair_fiber_equiv E F Q hQhom hQsurj P hPhom b
    (fun i => S i b) (fun i => T i b) (hn b) (hsq b) (hcross b)
  let k := fun b => (he b).choose
  have hk : ∀ b i,k b (S i b)=T i b := fun b => (he b).choose_spec.1
  have hkq : ∀ b v,P ⟨b,k b v⟩=Q ⟨b,v⟩ := fun b => (he b).choose_spec.2
  let H : Bundle.TotalSpace ℂ E ≃ Bundle.TotalSpace ℂ F := {
    toFun := fun v => ⟨v.1,k v.1 v.2⟩
    invFun := fun v => ⟨v.1,(k v.1).symm v.2⟩
    left_inv := by intro v;cases v;simp
    right_inv := by intro v;cases v;simp }
  have hc : Continuous H := complexLineMapTotal_continuous_of_pair E F
    (fun b => (k b).toLinearMap) S T hS hT hn (fun i b => hk b i)
  have hnT : ∀ b,∃ i,T i b≠0 := by
    intro b
    obtain ⟨i,hi⟩ := hn b
    refine ⟨i,?_⟩
    rw [← hk b i]
    intro hz
    exact hi ((k b).injective (hz.trans (map_zero (k b)).symm))
  have hci : Continuous H.symm := complexLineMapTotal_continuous_of_pair F E
    (fun b => (k b).symm.toLinearMap) T S hT hS hnT (by
      intro i b
      rw [← hk b i]
      exact (k b).symm_apply_apply (S i b))
  exact ⟨⟨H,hc,hci⟩,fun b => ⟨k b,fun _ => rfl,hk b⟩,fun v => hkq v.1 v.2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadraticLine_generating_pair_isomorphism
