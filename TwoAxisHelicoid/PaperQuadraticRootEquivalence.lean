import TwoAxisHelicoid.PaperComplexLineRootExtension

/-! An equivariant homeomorphism of actual quadratic root covers extends
to a complex-linear homeomorphism of the full line bundles, preserving their
quadratic maps, including the zero sections. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology
set_option maxHeartbeats 2000000

variable {B : Type*} [TopologicalSpace B] (E D : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ b,TopologicalSpace (D b)] [∀ b,AddCommGroup (D b)] [∀ b,Module ℂ (D b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ D)] [FiberBundle ℂ D] [VectorBundle ℂ ℂ D]

variable (Q : Bundle.TotalSpace ℂ E → ℂ) (P : Bundle.TotalSpace ℂ D → ℂ)
    (hQhom : ∀ (b : B) (a : ℂ) (v : E b),Q ⟨b,a • v⟩=a^2*Q ⟨b,v⟩)
    (hPhom : ∀ (b : B) (a : ℂ) (v : D b),P ⟨b,a • v⟩=a^2*P ⟨b,v⟩)
    (hQsurj : ∀ b,Function.Surjective (fun v : E b => Q ⟨b,v⟩))
    (H : QuadraticLineRoots E Q ≃ₜ QuadraticLineRoots D P)
    (hbase : ∀ r,(H r).1.1=r.1.1)
    (hdeck : ∀ r,H (quadraticLineRootDeck E Q hQhom r)=quadraticLineRootDeck D P hPhom (H r))

/-- Transport along the proved base equality, not a new model fiber. -/
def quadraticRootImage (b : B) (r : E b) (hr : Q ⟨b,r⟩=1) : D b :=
  cast (congrArg D (show (H ⟨⟨b,r⟩,hr⟩).1.1=b from hbase ⟨⟨b,r⟩,hr⟩))
    (H ⟨⟨b,r⟩,hr⟩).1.2

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [∀ b,TopologicalSpace (D b)] [∀ b,AddCommGroup (D b)] [∀ b,Module ℂ (D b)] [FiberBundle ℂ D] [VectorBundle ℂ ℂ D] in
theorem quadraticRootImage_total (b : B) (r : E b) (hr : Q ⟨b,r⟩=1) :
    (⟨b,quadraticRootImage E D Q P H hbase b r hr⟩ : Bundle.TotalSpace ℂ D)=
      (H ⟨⟨b,r⟩,hr⟩).1 := by
  unfold quadraticRootImage
  exact Bundle.TotalSpace.mk_cast (hbase ⟨⟨b,r⟩,hr⟩) (H ⟨⟨b,r⟩,hr⟩).1.2

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [∀ b,TopologicalSpace (D b)] [∀ b,AddCommGroup (D b)] [∀ b,Module ℂ (D b)] [FiberBundle ℂ D] [VectorBundle ℂ ℂ D] in
theorem quadraticRootImage_root (b : B) (r : E b) (hr : Q ⟨b,r⟩=1) :
    P ⟨b,quadraticRootImage E D Q P H hbase b r hr⟩=1 := by
  rw [quadraticRootImage_total]
  exact (H ⟨⟨b,r⟩,hr⟩).2

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [∀ b,TopologicalSpace (D b)] [FiberBundle ℂ D] [VectorBundle ℂ ℂ D] in
include hPhom in
theorem quadraticRootImage_ne_zero (b : B) (r : E b) (hr : Q ⟨b,r⟩=1) :
    quadraticRootImage E D Q P H hbase b r hr≠0 := by
  intro h
  have hh := quadraticRootImage_root E D Q P H hbase b r hr
  rw [h,quadraticLine_zero D P hPhom] at hh
  exact zero_ne_one hh

include hdeck in
theorem quadraticRootImage_neg (b : B) (r : E b) (hr : Q ⟨b,r⟩=1)
    (hrn : Q ⟨b,-r⟩=1) :
    quadraticRootImage E D Q P H hbase b (-r) hrn= -quadraticRootImage E D Q P H hbase b r hr := by
  apply Bundle.TotalSpace.mk_injective b
  rw [quadraticRootImage_total]
  have hh := congrArg Subtype.val (hdeck ⟨⟨b,r⟩,hr⟩)
  change (H ⟨⟨b,-r⟩,hrn⟩).1=⟨(H ⟨⟨b,r⟩,hr⟩).1.1,-(H ⟨⟨b,r⟩,hr⟩).1.2⟩ at hh
  rw [hh]
  have he := quadraticRootImage_total E D Q P H hbase b r hr
  exact congrArg (fun v : Bundle.TotalSpace ℂ D => (⟨v.1,-v.2⟩ : Bundle.TotalSpace ℂ D)) he.symm

def chosenQuadraticRoot (b : B) : E b := (hQsurj b 1).choose

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
theorem chosenQuadraticRoot_spec (b : B) : Q ⟨b,chosenQuadraticRoot E Q hQsurj b⟩=1 :=
  (hQsurj b 1).choose_spec

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hQhom in
theorem chosenQuadraticRoot_ne_zero (b : B) : chosenQuadraticRoot E Q hQsurj b≠0 := by
  intro h
  have hh := chosenQuadraticRoot_spec E Q hQsurj b
  rw [h,quadraticLine_zero E Q hQhom] at hh
  exact zero_ne_one hh

/-- The fiber equivalence is constructed from any chosen root; later
compatibility proves its restriction agrees with every point of H. -/
def quadraticRootExtensionFiber (b : B) : E b ≃ₗ[ℂ] D b :=
  complexLineRootEquiv E D b (chosenQuadraticRoot E Q hQsurj b)
    (chosenQuadraticRoot_ne_zero E Q hQhom hQsurj b)
    (quadraticRootImage E D Q P H hbase b _ (chosenQuadraticRoot_spec E Q hQsurj b))
    (quadraticRootImage_ne_zero E D Q P hPhom H hbase b _ (chosenQuadraticRoot_spec E Q hQsurj b))

include hdeck in
theorem quadraticRootExtensionFiber_root (b : B) (r : E b) (hr : Q ⟨b,r⟩=1) :
    quadraticRootExtensionFiber E D Q P hQhom hPhom hQsurj H hbase b r=
      quadraticRootImage E D Q P H hbase b r hr := by
  have he := quadraticLine_same_square E Q hQhom hQsurj b r
    (chosenQuadraticRoot E Q hQsurj b) (hr.trans (chosenQuadraticRoot_spec E Q hQsurj b).symm)
  rcases he with h | h
  · subst r
    exact complexLineRootEquiv_root E D b _ _ _ _
  · subst r
    rw [map_neg]
    rw [quadraticRootImage_neg E D Q P hQhom hPhom H hbase hdeck b
      (chosenQuadraticRoot E Q hQsurj b) (chosenQuadraticRoot_spec E Q hQsurj b)]
    exact congrArg Neg.neg (complexLineRootEquiv_root E D b _ _ _ _)


local notation "F₀" => quadraticRootExtensionFiber E D Q P hQhom hPhom hQsurj H hbase

def quadraticRootExtensionEquiv : Bundle.TotalSpace ℂ E ≃ Bundle.TotalSpace ℂ D where
  toFun v := ⟨v.1,F₀ v.1 v.2⟩
  invFun v := ⟨v.1,(F₀ v.1).symm v.2⟩
  left_inv v := by dsimp only;rw [LinearEquiv.symm_apply_apply]
  right_inv v := by dsimp only;rw [LinearEquiv.apply_symm_apply]

include hdeck in
theorem quadraticRootExtensionEquiv_root (r : QuadraticLineRoots E Q) :
    quadraticRootExtensionEquiv E D Q P hQhom hPhom hQsurj H hbase r.1=(H r).1 := by
  change (⟨r.1.1,F₀ r.1.1 r.1.2⟩ : Bundle.TotalSpace ℂ D)=(H r).1
  rw [quadraticRootExtensionFiber_root E D Q P hQhom hPhom hQsurj H hbase hdeck]
  exact quadraticRootImage_total E D Q P H hbase r.1.1 r.1.2 r.2

include hdeck in
theorem quadraticRootExtensionEquiv_continuous (hQ : Continuous Q) :
    Continuous (quadraticRootExtensionEquiv E D Q P hQhom hPhom hQsurj H hbase) := by
  apply complexLineMapTotal_continuous_of_roots E D Q hQ hQhom hQsurj
    (fun b => (F₀ b).toLinearMap)
  exact (continuous_subtype_val.comp H.continuous).congr
    (fun r => (quadraticRootExtensionEquiv_root E D Q P hQhom hPhom hQsurj H hbase hdeck r).symm)

include hdeck in
theorem quadraticRootExtensionEquiv_inverse_root (s : QuadraticLineRoots D P) :
    (quadraticRootExtensionEquiv E D Q P hQhom hPhom hQsurj H hbase).symm s.1=(H.symm s).1 := by
  have hh := quadraticRootExtensionEquiv_root E D Q P hQhom hPhom hQsurj H hbase hdeck (H.symm s)
  rw [H.apply_symm_apply] at hh
  apply (quadraticRootExtensionEquiv E D Q P hQhom hPhom hQsurj H hbase).injective
  rw [Equiv.apply_symm_apply,hh]

include hdeck in
theorem quadraticRootExtensionEquiv_inverse_continuous (hP : Continuous P)
    (hPsurj : ∀ b,Function.Surjective (fun v : D b => P ⟨b,v⟩)) :
    Continuous (quadraticRootExtensionEquiv E D Q P hQhom hPhom hQsurj H hbase).symm := by
  apply complexLineMapTotal_continuous_of_roots D E P hP hPhom hPsurj
    (fun b => (F₀ b).symm.toLinearMap)
  exact (continuous_subtype_val.comp H.symm.continuous).congr
    (fun r => (quadraticRootExtensionEquiv_inverse_root E D Q P hQhom hPhom hQsurj H hbase hdeck r).symm)

/-- An actual homeomorphism of total spaces, not just equivalence of a
finite list of characters or a renamed fiber model. -/
def quadraticRootExtensionHomeomorph (hQ : Continuous Q) (hP : Continuous P)
    (hPsurj : ∀ b,Function.Surjective (fun v : D b => P ⟨b,v⟩)) :
    Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ D where
  toEquiv := quadraticRootExtensionEquiv E D Q P hQhom hPhom hQsurj H hbase
  continuous_toFun := quadraticRootExtensionEquiv_continuous E D Q P hQhom hPhom hQsurj H hbase hdeck hQ
  continuous_invFun := quadraticRootExtensionEquiv_inverse_continuous E D Q P hQhom hPhom hQsurj H hbase hdeck hP hPsurj

theorem quadraticRootExtensionEquiv_square (v : Bundle.TotalSpace ℂ E) :
    P (quadraticRootExtensionEquiv E D Q P hQhom hPhom hQsurj H hbase v)=Q v := by
  let r := chosenQuadraticRoot E Q hQsurj v.1
  have hr : Q ⟨v.1,r⟩=1 := chosenQuadraticRoot_spec E Q hQsurj v.1
  have hnr : r≠0 := chosenQuadraticRoot_ne_zero E Q hQhom hQsurj v.1
  let s := quadraticRootImage E D Q P H hbase v.1 r hr
  have hs : P ⟨v.1,s⟩=1 := quadraticRootImage_root E D Q P H hbase v.1 r hr
  let a := complexLineRootCoordinate E v.1 r hnr v.2
  have hv : a • r=v.2 := complexLineRootCoordinate_spec E v.1 r hnr v.2
  change P ⟨v.1,a • s⟩=Q v
  rw [hPhom,hs,mul_one]
  have hh := hQhom v.1 a r
  rw [hv,hr,mul_one] at hh
  exact hh.symm

include hdeck hbase hQsurj in
/-- The complete extension statement: actual topology, complex linear
fiber maps, preservation of the square, and agreement on every root. -/
theorem quadratic_root_homeomorph_extends_linearly (hQ : Continuous Q) (hP : Continuous P)
    (hPsurj : ∀ b,Function.Surjective (fun v : D b => P ⟨b,v⟩)) :
    ∃ G : Bundle.TotalSpace ℂ E ≃ₜ Bundle.TotalSpace ℂ D,
      (∀ b,∃ g : E b ≃ₗ[ℂ] D b,∀ v : E b,G ⟨b,v⟩=⟨b,g v⟩) ∧
      (∀ v,P (G v)=Q v) ∧ (∀ r : QuadraticLineRoots E Q,G r.1=(H r).1) := by
  refine ⟨quadraticRootExtensionHomeomorph E D Q P hQhom hPhom hQsurj H hbase hdeck hQ hP hPsurj,
    ?_,quadraticRootExtensionEquiv_square E D Q P hQhom hPhom hQsurj H hbase,
    quadraticRootExtensionEquiv_root E D Q P hQhom hPhom hQsurj H hbase hdeck⟩
  intro b
  exact ⟨F₀ b,fun _ => rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadraticRootExtensionFiber_root

#print axioms TwoAxisHelicoid.Paper.quadratic_root_homeomorph_extends_linearly
