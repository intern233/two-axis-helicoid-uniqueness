import TwoAxisHelicoid.PaperQuadraticLineRootCover

/-! Extending maps of actual quadratic root covers to actual complex line
bundles. Linearity and continuity are proved separately from the root data. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology
set_option maxHeartbeats 1500000

variable {B : Type*} [TopologicalSpace B] (E : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

/-- The unique linear coordinate sending a chosen nonzero fiber vector to 1. -/
def complexLineRootCoordinate (b : B) (r : E b) (hr : r≠0) : E b ≃ₗ[ℂ] ℂ := by
  let e := trivializationAt ℂ E b
  let k := e.continuousLinearEquivAt ℂ b (mem_baseSet_trivializationAt ℂ E b)
  have hk : k r≠0 := fun h => hr (k.injective (h.trans (map_zero k).symm))
  exact {
    toFun := fun v => k v/k r
    invFun := fun z => z • r
    left_inv := fun v => k.injective (by simp only [map_smul,smul_eq_mul];exact div_mul_cancel₀ _ hk)
    right_inv := fun z => by simp only [map_smul,smul_eq_mul];exact mul_div_cancel_right₀ _ hk
    map_add' := fun v w => by simp only [map_add,add_div]
    map_smul' := fun a v => by simp only [map_smul,smul_eq_mul,RingHom.id_apply];ring }

@[simp] theorem complexLineRootCoordinate_symm (b : B) (r : E b) (hr : r≠0) (z : ℂ) :
    (complexLineRootCoordinate E b r hr).symm z=z • r := rfl

@[simp] theorem complexLineRootCoordinate_self (b : B) (r : E b) (hr : r≠0) :
    complexLineRootCoordinate E b r hr r=1 := by
  apply (complexLineRootCoordinate E b r hr).symm.injective
  rw [LinearEquiv.symm_apply_apply,complexLineRootCoordinate_symm,one_smul]

theorem complexLineRootCoordinate_spec (b : B) (r : E b) (hr : r≠0) (v : E b) :
    complexLineRootCoordinate E b r hr v • r=v :=
  (complexLineRootCoordinate E b r hr).symm_apply_apply v

variable (D : B → Type*)
  [∀ b,TopologicalSpace (D b)] [∀ b,AddCommGroup (D b)] [∀ b,Module ℂ (D b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ D)] [FiberBundle ℂ D] [VectorBundle ℂ ℂ D]

def complexLineRootEquiv (b : B) (r : E b) (hr : r≠0) (s : D b) (hs : s≠0) : E b ≃ₗ[ℂ] D b :=
  (complexLineRootCoordinate E b r hr).trans (complexLineRootCoordinate D b s hs).symm

@[simp] theorem complexLineRootEquiv_apply (b : B) (r : E b) (hr : r≠0) (s : D b) (hs : s≠0)
    (v : E b) : complexLineRootEquiv E D b r hr s hs v=complexLineRootCoordinate E b r hr v • s := rfl

@[simp] theorem complexLineRootEquiv_root (b : B) (r : E b) (hr : r≠0) (s : D b) (hs : s≠0) :
    complexLineRootEquiv E D b r hr s hs r=s := by
  rw [complexLineRootEquiv_apply,complexLineRootCoordinate_self,one_smul]

def complexLineMapTotal (F : ∀ b,E b →ₗ[ℂ] D b) (v : Bundle.TotalSpace ℂ E) : Bundle.TotalSpace ℂ D :=
  ⟨v.1,F v.1 v.2⟩


/-- Fiberwise linearity is enough to extend continuity from the actual
quadratic roots to the whole total space, including the zero section. -/
theorem complexLineMapTotal_continuous_of_roots
    (Q : Bundle.TotalSpace ℂ E → ℂ) (hQ : Continuous Q)
    (hhom : ∀ (b : B) (a : ℂ) (v : E b),Q ⟨b,a • v⟩=a^2*Q ⟨b,v⟩)
    (hsurj : ∀ b,Function.Surjective (fun v : E b => Q ⟨b,v⟩))
    (F : ∀ b,E b →ₗ[ℂ] D b)
    (hF : Continuous (fun r : QuadraticLineRoots E Q => complexLineMapTotal E D F r.1)) :
    Continuous (complexLineMapTotal E D F) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  obtain ⟨r,hr⟩ := hsurj v₀.1 1
  let r₀ : QuadraticLineRoots E Q := ⟨⟨v₀.1,r⟩,hr⟩
  have hp := quadraticLineRootProjection_isCoveringMap E Q hQ hhom hsurj
  obtain ⟨t,ht,he⟩ := hp.isLocalHomeomorph r₀
  have hb : v₀.1∈t.target := by
    have hh := t.map_source ht
    rw [← he] at hh
    exact hh
  have hs₀ : t.symm v₀.1=r₀ := by
    have hh := t.left_inv ht
    rw [← he] at hh
    exact hh
  have hsbase : ∀ b∈t.target,(t.symm b).1.1=b := by
    intro b hb
    change quadraticLineRootProjection E Q (t.symm b)=b
    rw [he]
    exact t.right_inv hb
  let e := trivializationAt ℂ E v₀.1
  have hev : v₀∈e.source := e.mem_source.mpr (mem_baseSet_trivializationAt ℂ E v₀.1)
  have her : r₀.1∈e.source := e.mem_source.mpr (mem_baseSet_trivializationAt ℂ E v₀.1)
  have hs : ContinuousAt (fun v : Bundle.TotalSpace ℂ E => t.symm v.1) v₀ :=
    (t.symm.continuousAt hb).comp (FiberBundle.continuous_proj ℂ E).continuousAt
  have hrv : ContinuousAt (fun v : Bundle.TotalSpace ℂ E => (t.symm v.1).1) v₀ :=
    continuous_subtype_val.continuousAt.comp hs
  have hn : (e (t.symm v₀.1).1).2≠0 := by
    rw [hs₀]
    let k := e.continuousLinearEquivAt ℂ v₀.1 (mem_baseSet_trivializationAt ℂ E v₀.1)
    intro h
    have hz : r=0 := k.injective (h.trans (map_zero k).symm)
    exact quadraticLineRoot_ne_zero E Q hhom r₀ hz
  have hed : ContinuousAt (fun v : Bundle.TotalSpace ℂ E => (e (t.symm v.1).1).2) v₀ := by
    have hh : ContinuousAt e (t.symm v₀.1).1 := by rw [hs₀];exact e.continuousAt her
    exact (hh.comp (f:=fun v : Bundle.TotalSpace ℂ E => (t.symm v.1).1) hrv).snd
  have ha := (e.continuousAt hev).snd.div hed hn
  have hfr := hF.continuousAt.comp hs
  have hc := (complexLineScale_continuous D).continuousAt.comp (ha.prodMk hfr)
  apply hc.congr_of_eventuallyEq
  have hn₁ := (FiberBundle.continuous_proj ℂ E).continuousAt.eventually (t.open_target.mem_nhds hb)
  have hn₂ := (FiberBundle.continuous_proj ℂ E).continuousAt.eventually
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ E v₀.1))
  filter_upwards [hn₁,hn₂] with v hv₁ hv₂
  have hrbase := hsbase v.1 hv₁
  have hrep : v=complexLineScale E ((e v).2/(e (t.symm v.1).1).2,(t.symm v.1).1) := by
    obtain ⟨b,w⟩ := v
    change (t.symm b).1.1=b at hrbase
    generalize htu : t.symm b=rr at hrbase ⊢
    rcases rr with ⟨⟨c,u⟩,hu⟩
    change c=b at hrbase
    subst c
    let k := e.continuousLinearEquivAt ℂ b hv₂
    have hku : k u≠0 := by
      intro hh
      have hz : u=0 := k.injective (hh.trans (map_zero k).symm)
      let hr' : QuadraticLineRoots E Q := ⟨⟨b,u⟩,hu⟩
      exact quadraticLineRoot_ne_zero E Q hhom hr' hz
    apply congrArg (fun z : E b => (⟨b,z⟩ : Bundle.TotalSpace ℂ E))
    apply k.injective
    change k w=k (((e ⟨b,w⟩).2/(e ⟨b,u⟩).2) • u)
    rw [map_smul]
    exact (div_mul_cancel₀ (k w) hku).symm
  calc
    complexLineMapTotal E D F v=
        complexLineMapTotal E D F (complexLineScale E
          ((e v).2/(e (t.symm v.1).1).2,(t.symm v.1).1)) := congrArg _ hrep
    _=complexLineScale D ((e v).2/(e (t.symm v.1).1).2,
        complexLineMapTotal E D F (t.symm v.1).1) := by
      dsimp only [complexLineMapTotal,complexLineScale]
      rw [map_smul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complexLineRootCoordinate_spec
#print axioms TwoAxisHelicoid.Paper.complexLineRootEquiv_root

#print axioms TwoAxisHelicoid.Paper.complexLineMapTotal_continuous_of_roots
