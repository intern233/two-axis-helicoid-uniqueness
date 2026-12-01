import TwoAxisHelicoid.PaperQuadraticGeneratingPair

/-! Literal two-spinor form determines the actual quadratic line bundle.
The proof works on arbitrary base spaces and uses ordinary bundle topology. -/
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

def quadraticPairForm (b : B) (S : Fin 2 → E b) : Fin 3 → ℂ :=
  ![Q ⟨b,S 0⟩-Q ⟨b,S 1⟩,I*(Q ⟨b,S 0⟩+Q ⟨b,S 1⟩),
    (1/2:ℂ)*(Q ⟨b,S 0+S 1⟩-Q ⟨b,S 0-S 1⟩)]

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hQhom in
theorem quadraticLine_cross_self (b : B) (u : E b) :
    Q ⟨b,u+u⟩-Q ⟨b,u-u⟩=4*Q ⟨b,u⟩ := by
  rw [show u+u=(2:ℂ) • u by module,sub_self,hQhom,quadraticLine_zero E Q hQhom]
  ring

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hQhom in
theorem quadraticLine_cross_symm (b : B) (u v : E b) :
    Q ⟨b,u+v⟩-Q ⟨b,u-v⟩=Q ⟨b,v+u⟩-Q ⟨b,v-u⟩ := by
  have hn : Q ⟨b,v-u⟩=Q ⟨b,u-v⟩ := by
    rw [show v-u=(-1:ℂ) • (u-v) by module,hQhom]
    ring
  rw [hn,add_comm u v]

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] in
include hQhom hPhom in
theorem quadraticPairForm_eq_data (b : B) (S : Fin 2 → E b) (T : Fin 2 → F b)
    (he : quadraticPairForm E Q b S=quadraticPairForm F P b T) :
    (∀ i,Q ⟨b,S i⟩=P ⟨b,T i⟩) ∧
    ∀ i j,Q ⟨b,S i+S j⟩-Q ⟨b,S i-S j⟩=
      P ⟨b,T i+T j⟩-P ⟨b,T i-T j⟩ := by
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  dsimp [quadraticPairForm] at h0 h1 h2
  have sum : Q ⟨b,S 0⟩+Q ⟨b,S 1⟩=P ⟨b,T 0⟩+P ⟨b,T 1⟩ := mul_left_cancel₀ I_ne_zero h1
  have s0 : Q ⟨b,S 0⟩=P ⟨b,T 0⟩ := by linear_combination (h0+sum)/2
  have s1 : Q ⟨b,S 1⟩=P ⟨b,T 1⟩ := by linear_combination (sum-h0)/2
  have cross : Q ⟨b,S 0+S 1⟩-Q ⟨b,S 0-S 1⟩=
      P ⟨b,T 0+T 1⟩-P ⟨b,T 0-T 1⟩ := by linear_combination 2*h2
  refine ⟨?_,?_⟩
  · intro i;fin_cases i;exact s0;exact s1
  · intro i j
    fin_cases i <;> fin_cases j
    · rw [quadraticLine_cross_self E Q hQhom,quadraticLine_cross_self F P hPhom]
      exact congrArg (fun w : ℂ => 4*w) s0
    · exact cross
    · rw [quadraticLine_cross_symm E Q hQhom,quadraticLine_cross_symm F P hPhom]
      exact cross
    · rw [quadraticLine_cross_self E Q hQhom,quadraticLine_cross_self F P hPhom]
      exact congrArg (fun w : ℂ => 4*w) s1

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hQhom in
theorem quadraticPairForm_ne_zero_pair (b : B) (S : Fin 2 → E b)
    (hn : quadraticPairForm E Q b S≠0) : ∃ i,S i≠0 := by
  by_contra h
  push Not at h
  apply hn
  ext j
  fin_cases j <;> simp [quadraticPairForm,h,quadraticLine_zero E Q hQhom]

include hQhom hQsurj hPhom in
theorem spin_lift_line_isomorphism
    (S : Fin 2 → ∀ b,E b) (T : Fin 2 → ∀ b,F b)
    (hS : ∀ i,Continuous (fun b => (⟨b,S i b⟩ : Bundle.TotalSpace ℂ E)))
    (hT : ∀ i,Continuous (fun b => (⟨b,T i b⟩ : Bundle.TotalSpace ℂ F)))
    (hn : ∀ b,quadraticPairForm E Q b (fun i => S i b)≠0)
    (he : ∀ b,quadraticPairForm E Q b (fun i => S i b)=quadraticPairForm F P b (fun i => T i b)) :
    ∃ K : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ F,
      (∀ b,∃ k : E b ≃ₗ[ℂ] F b,(∀ v,K ⟨b,v⟩=⟨b,k v⟩) ∧ ∀ i,k (S i b)=T i b) ∧
      ∀ v,P (K v)=Q v := by
  have data := fun b => quadraticPairForm_eq_data E F Q hQhom P hPhom b _ _ (he b)
  exact quadraticLine_generating_pair_isomorphism E F Q hQhom hQsurj P hPhom S T hS hT
    (fun b => quadraticPairForm_ne_zero_pair E Q hQhom b _ (hn b))
    (fun b => (data b).1) (fun b => (data b).2)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_lift_line_isomorphism
