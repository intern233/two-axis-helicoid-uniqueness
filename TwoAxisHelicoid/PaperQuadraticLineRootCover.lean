import TwoAxisHelicoid.PaperLocalQuadraticRoot
import Mathlib.Topology.VectorBundle.Basic

/-! The dz-square roots of an arbitrary genuine complex line bundle with a
continuous nondegenerate quadratic fiber map form a genuine double cover.
The covering property is a conclusion, not a field of spin-structure data. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology
set_option maxHeartbeats 1500000

variable {B : Type*} [TopologicalSpace B] (E : B → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

variable (Q : Bundle.TotalSpace ℂ E → ℂ) (hQ : Continuous Q)
  (hhom : ∀ (b : B) (a : ℂ) (v : E b),Q ⟨b,a • v⟩=a^2*Q ⟨b,v⟩)
  (hsurj : ∀ b,Function.Surjective (fun v : E b => Q ⟨b,v⟩))

abbrev QuadraticLineRoots := {v : Bundle.TotalSpace ℂ E // Q v=1}

def quadraticLineRootProjection (v : QuadraticLineRoots E Q) : B := v.1.1

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] in
theorem quadraticLineRootProjection_continuous : Continuous (quadraticLineRootProjection E Q) :=
  (FiberBundle.continuous_proj ℂ E).comp continuous_subtype_val

variable (e : Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → B)) [e.IsLinear ℂ]

def quadraticLineCoefficient (b : e.baseSet) : ℂ := Q ⟨b.1,e.symm b.1 1⟩

omit [∀ b,TopologicalSpace (E b)] [∀ b,Module ℂ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [e.IsLinear ℂ] in
include hQ in
theorem quadraticLineCoefficient_continuous : Continuous (quadraticLineCoefficient E Q e) := by
  apply hQ.comp
  exact e.continuousOn_symm.comp_continuous
    (continuous_subtype_val.prodMk continuous_const) (fun b => ⟨b.2,Set.mem_univ _⟩)

omit [VectorBundle ℂ ℂ E] in
include hhom in
theorem quadraticLineCoefficient_factor (b : B) (hb : b∈e.baseSet) (v : E b) :
    Q ⟨b,v⟩=(e ⟨b,v⟩).2^2*quadraticLineCoefficient E Q e ⟨b,hb⟩ := by
  have hv : v=(e ⟨b,v⟩).2 • e.symm b 1 := by
    calc
      v=e.symm b (e ⟨b,v⟩).2 := (e.symm_apply_apply_mk hb v).symm
      _=(e ⟨b,v⟩).2 • e.symm b 1 := by
        simpa using (e.continuousLinearEquivAt ℂ b hb).symm.map_smul (e ⟨b,v⟩).2 (1 : ℂ)
  calc
    Q ⟨b,v⟩=Q ⟨b,(e ⟨b,v⟩).2 • e.symm b 1⟩ := congrArg (fun w : E b => Q ⟨b,w⟩) hv
    _=_ := hhom b _ _

omit [VectorBundle ℂ ℂ E] in
include hhom hsurj in
theorem quadraticLineCoefficient_ne_zero (b : e.baseSet) : quadraticLineCoefficient E Q e b≠0 := by
  intro h
  obtain ⟨v,hv⟩ := hsurj b.1 1
  change Q ⟨b.1,v⟩=1 at hv
  have hf := quadraticLineCoefficient_factor E Q hhom e b.1 b.2 v
  rw [hv,h,mul_zero] at hf
  exact one_ne_zero hf


def quadraticRootRestrictSwap (U : Set B) :
    (quadraticLineRootProjection E Q ⁻¹' U) ≃ₜ
      {v : (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → B) ⁻¹' U // Q v.1=1} where
  toFun r := ⟨⟨r.1.1,r.2⟩,r.1.2⟩
  invFun r := ⟨⟨r.1.1,r.2⟩,r.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- This is a homeomorphism of actual root spaces, obtained by restricting
an existing linear bundle trivialization; no topology is redefined. -/
def quadraticLineRootChart :
    (quadraticLineRootProjection E Q ⁻¹' e.baseSet) ≃ₜ
      WeightedSquareRoots (quadraticLineCoefficient E Q e) :=
  (quadraticRootRestrictSwap E Q e.baseSet).trans
    ((e.preimageHomeomorph subset_rfl).subtype (fun r => by
      rw [e.preimageHomeomorph_apply]
      change Q r.1=1 ↔ (e r.1).2^2*quadraticLineCoefficient E Q e ⟨r.1.1,r.2⟩=1
      rw [quadraticLineCoefficient_factor E Q hhom e r.1.1 r.2 r.1.2]))

omit [VectorBundle ℂ ℂ E] in
theorem quadraticLineRootChart_base (r : quadraticLineRootProjection E Q ⁻¹' e.baseSet) :
    (quadraticLineRootChart E Q hhom e r).1.1.1=quadraticLineRootProjection E Q r.1 := by
  change ((e.preimageHomeomorph subset_rfl) ⟨r.1.1,r.2⟩).1.1=_
  rw [e.preimageHomeomorph_apply]
  rfl

include hQ hhom hsurj in
/-- In particular the defining square-map hypotheses imply the covering
condition, which therefore need not be assumed as external geometric input. -/
theorem quadraticLineRootProjection_isCoveringMap :
    IsCoveringMap (quadraticLineRootProjection E Q) := by
  intro b
  let e := trivializationAt ℂ E b
  have hb : b∈e.baseSet := mem_baseSet_trivializationAt ℂ E b
  have hcov := (weightedSquareProjection_isCoveringMap
    (quadraticLineCoefficient E Q e) (quadraticLineCoefficient_continuous E Q hQ e)
      (quadraticLineCoefficient_ne_zero E Q hhom hsurj e)).comp_homeomorph
        (quadraticLineRootChart E Q hhom e)
  have heq : weightedSquareProjection (quadraticLineCoefficient E Q e) ∘
      quadraticLineRootChart E Q hhom e =
        e.baseSet.restrictPreimage (quadraticLineRootProjection E Q) := by
    funext r
    apply Subtype.ext
    exact quadraticLineRootChart_base E Q hhom e r
  rw [heq] at hcov
  exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage e.baseSet e.open_baseSet
    (e.open_baseSet.preimage (quadraticLineRootProjection_continuous E Q)) hcov b hb


def complexLineScale (p : ℂ × Bundle.TotalSpace ℂ E) : Bundle.TotalSpace ℂ E :=
  ⟨p.2.1,p.1 • p.2.2⟩

theorem complexLineScale_continuous : Continuous (complexLineScale E) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  have hp : ContinuousAt (fun q : ℂ × Bundle.TotalSpace ℂ E => q.2) p := continuousAt_snd
  have hh := (FiberBundle.continuousAt_totalSpace ℂ _).mp hp
  refine ⟨hh.1,?_⟩
  let e := trivializationAt ℂ E p.2.1
  have he : p.2.1∈e.baseSet := mem_baseSet_trivializationAt ℂ E p.2.1
  have hn : ∀ᶠ q : ℂ × Bundle.TotalSpace ℂ E in 𝓝 p,q.2.1∈e.baseSet :=
    hh.1.eventually (e.open_baseSet.mem_nhds he)
  have hc := continuousAt_fst.smul hh.2
  apply hc.congr_of_eventuallyEq
  filter_upwards [hn] with q hq
  exact (e.linear ℂ hq).map_smul q.1 q.2.2

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hhom in
theorem quadraticLine_zero (b : B) : Q ⟨b,(0 : E b)⟩=0 := by
  simpa using hhom b 0 (0 : E b)

include hhom in
def quadraticLineRootNeg (r : QuadraticLineRoots E Q) : QuadraticLineRoots E Q :=
  ⟨⟨r.1.1,-r.1.2⟩,by simpa [r.2] using hhom r.1.1 (-1) r.1.2⟩

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
theorem quadraticLineRootNeg_involutive : Function.Involutive (quadraticLineRootNeg E Q hhom) := by
  intro r
  apply Subtype.ext
  change (⟨r.1.1,- -r.1.2⟩ : Bundle.TotalSpace ℂ E)=r.1
  simp only [neg_neg]

theorem quadraticLineRootNeg_continuous : Continuous (quadraticLineRootNeg E Q hhom) := by
  have hc : Continuous (fun r : QuadraticLineRoots E Q => complexLineScale E ((-1 : ℂ),r.1)) :=
    (complexLineScale_continuous E).comp (continuous_const.prodMk continuous_subtype_val)
  have he : (fun r : QuadraticLineRoots E Q => complexLineScale E ((-1 : ℂ),r.1))=
      (fun r => (quadraticLineRootNeg E Q hhom r).1) := by funext r; simp [complexLineScale,quadraticLineRootNeg]
  rw [he] at hc
  exact hc.subtype_mk _

def quadraticLineRootDeck : QuadraticLineRoots E Q ≃ₜ QuadraticLineRoots E Q where
  toFun := quadraticLineRootNeg E Q hhom
  invFun := quadraticLineRootNeg E Q hhom
  left_inv := quadraticLineRootNeg_involutive E Q hhom
  right_inv := quadraticLineRootNeg_involutive E Q hhom
  continuous_toFun := quadraticLineRootNeg_continuous E Q hhom
  continuous_invFun := quadraticLineRootNeg_continuous E Q hhom

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
include hhom in
theorem quadraticLineRoot_ne_zero (r : QuadraticLineRoots E Q) : r.1.2≠0 := by
  intro h
  have hr := r.2
  change Q ⟨r.1.1,r.1.2⟩=1 at hr
  rw [h,quadraticLine_zero E Q hhom] at hr
  exact zero_ne_one hr

theorem quadraticLineRootDeck_free (r : QuadraticLineRoots E Q) : quadraticLineRootDeck E Q hhom r≠r := by
  intro h
  have hv : -r.1.2=r.1.2 := (Bundle.TotalSpace.mk_injective r.1.1) (congrArg Subtype.val h)
  let e := trivializationAt ℂ E r.1.1
  let k := e.continuousLinearEquivAt ℂ r.1.1 (mem_baseSet_trivializationAt ℂ E r.1.1)
  have hk := congrArg k hv
  rw [map_neg] at hk
  have hz : k r.1.2=0 := by linear_combination - (1/2 : ℂ)*hk
  have hz' : r.1.2=0 := k.injective (hz.trans (map_zero k).symm)
  exact quadraticLineRoot_ne_zero E Q hhom r hz'

include hhom hsurj in
theorem quadraticLine_same_square (b : B) (v w : E b) (he : Q ⟨b,v⟩=Q ⟨b,w⟩) :
    v=w ∨ v= -w := by
  let e := trivializationAt ℂ E b
  have hb : b∈e.baseSet := mem_baseSet_trivializationAt ℂ E b
  have hn := quadraticLineCoefficient_ne_zero E Q hhom hsurj e ⟨b,hb⟩
  rw [quadraticLineCoefficient_factor E Q hhom e b hb v,
    quadraticLineCoefficient_factor E Q hhom e b hb w] at he
  have hs := mul_right_cancel₀ hn he
  let k := e.continuousLinearEquivAt ℂ b hb
  change (k v)^2=(k w)^2 at hs
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs with hh | hh
  · exact Or.inl (k.injective hh)
  · exact Or.inr (k.injective (hh.trans (map_neg k w).symm))

include hsurj in
theorem quadraticLineRootProjection_fibers (x y : QuadraticLineRoots E Q) :
    quadraticLineRootProjection E Q x=quadraticLineRootProjection E Q y ↔
      x=y ∨ x=quadraticLineRootDeck E Q hhom y := by
  constructor
  · rcases x with ⟨⟨b,v⟩,hv⟩
    rcases y with ⟨⟨c,w⟩,hw⟩
    intro h
    change b=c at h
    subst c
    rcases quadraticLine_same_square E Q hhom hsurj b v w (hv.trans hw.symm) with hh | hh
    · left
      cases hh
      rfl
    · right
      apply Subtype.ext
      exact congrArg (fun u : E b => (⟨b,u⟩ : Bundle.TotalSpace ℂ E)) hh
  · rintro (rfl | rfl) <;> rfl

omit [TopologicalSpace B] [∀ b,TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
omit [∀ b,Module ℂ (E b)] [∀ b,AddCommGroup (E b)] in
include hsurj in
theorem quadraticLineRootProjection_surjective : Function.Surjective (quadraticLineRootProjection E Q) := by
  intro b
  obtain ⟨v,hv⟩ := hsurj b 1
  exact ⟨⟨⟨b,v⟩,hv⟩,rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadraticLineCoefficient_factor
#print axioms TwoAxisHelicoid.Paper.quadraticLineCoefficient_ne_zero

#print axioms TwoAxisHelicoid.Paper.quadraticLineRootProjection_isCoveringMap

#print axioms TwoAxisHelicoid.Paper.quadraticLineRootDeck_free
#print axioms TwoAxisHelicoid.Paper.quadraticLineRootProjection_fibers
