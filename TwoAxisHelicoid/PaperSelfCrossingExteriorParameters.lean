import TwoAxisHelicoid.PaperResolvedCrossingMultiplicity
import TwoAxisHelicoid.PaperSelfCrossingComponentTangents

/-! The retained parameters of a loop cut about zero and an interior time. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set

def spinCircleParameter (t : ℝ) : OrientationCircle := t
def spinShiftedParameter (s t : ℝ) : OrientationCircle := (t+s : ℝ)

theorem spinCircle_in_cutExterior {δ s x : ℝ} (hp : 0<δ) (small₁ : 8*δ < 1-s)
    (small₂ : 8*δ < s) (hx : x∈ Ico (0:ℝ) 1) :
    (x : OrientationCircle)∈spinCutExterior spinCircleParameter (spinShiftedParameter s) δ ↔
    x∈ Icc (s+2*δ) (1-2*δ) ∨ x∈Icc (2*δ) (s-2*δ) := by
  have uniq {u v : ℝ} (hu : u∈Ico (0:ℝ) 1) (hv : v∈Ico (0:ℝ) 1)
      (eq : (u:OrientationCircle)=v) : u=v :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0) (by simpa using hu) (by simpa using hv)).mp eq
  constructor
  · intro keep
    have left : 2*δ≤x := by
      by_contra! h
      exact keep (Or.inl ⟨x,⟨by linarith [hx.1],h⟩,rfl⟩)
    have right : x ≤ 1-2*δ := by
      by_contra! h
      have he := AddCircle.coe_add_period (1:ℝ) (x-1)
      exact keep (Or.inl ⟨x-1,⟨by linarith,by linarith [hx.2]⟩,
        by simpa only [spinCircleParameter,sub_add_cancel] using he.symm⟩)
    by_cases b : x ≤ s-2*δ
    · exact Or.inr ⟨left,b⟩
    · refine Or.inl ⟨?_,right⟩
      by_contra! h
      exact keep (Or.inr ⟨x-s,⟨by linarith,by linarith⟩,by simp [spinShiftedParameter]⟩)
  · intro h
    have xb : 2*δ≤x ∧ x≤1-2*δ := by
      rcases h with h|h <;> constructor <;> linarith [h.1,h.2]
    rintro (⟨t,ht,eq⟩|⟨t,ht,eq⟩)
    · change (t : OrientationCircle) = x at eq
      by_cases t0 : 0≤t
      · have same := uniq (show t∈Ico (0:ℝ) 1 from ⟨t0,by linarith [ht.2]⟩) hx eq
        linarith [ht.2,xb.1]
      · have same := uniq (show t+1∈Ico (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith⟩) hx
          ((AddCircle.coe_add_period (1:ℝ) t).trans eq)
        linarith [ht.1,xb.2]
    · change ((t+s:ℝ):OrientationCircle) = x at eq
      have same := uniq (show t+s∈Ico (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith [ht.2]⟩) hx eq
      rcases h with h|h <;> linarith [ht.1,ht.2,h.1,h.2]

theorem selfCrossing_exterior_parameter_equivalence {δ s : ℝ} (hp : 0<δ) (small₁ : 8*δ < 1-s)
    (small₂ : 8*δ < s) :
    ∃ e : (Icc (2*δ) (1-s-2*δ) ⊕ Icc (2*δ) (s-2*δ)) ≃
      spinCutExterior spinCircleParameter (spinShiftedParameter s) δ,
      (∀ t,(e (Sum.inl t)).val=spinShiftedParameter s t.val) ∧
        ∀ t,(e (Sum.inr t)).val=spinCircleParameter t.val := by
  let J := Icc (2*δ) (1-s-2*δ)
  let K := Icc (2*δ) (s-2*δ)
  let B := spinCutExterior spinCircleParameter (spinShiftedParameter s) δ
  let enc : J ⊕ K → ℝ := Sum.elim (fun q => q.val+s) Subtype.val
  have valRange (v : J ⊕ K) : enc v∈Icc (s+2*δ) (1-2*δ) ∨ enc v∈K := by
    cases v with
    | inl q => left;change q.val+s∈Icc (s+2*δ) (1-2*δ);constructor <;> linarith [q.property.1,q.property.2]
    | inr q => exact Or.inr q.property
  have unit (v : J ⊕ K) : enc v∈Ico (0:ℝ) 1 := by
    rcases valRange v with h|h <;> constructor <;> linarith [h.1,h.2]
  let par (v : J ⊕ K) : B := ⟨(enc v:OrientationCircle),
    (spinCircle_in_cutExterior hp small₁ small₂ (unit v)).mpr (valRange v)⟩
  have inj : Function.Injective par := by
    intro a b h
    have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0)
      (show enc a∈Ico (0:ℝ) (0+1) by simpa using unit a)
      (show enc b∈Ico (0:ℝ) (0+1) by simpa using unit b)).mp (congrArg Subtype.val h)
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change a.val+s=b.val+s at eq
        exact congrArg Sum.inl (Subtype.ext (add_right_cancel eq))
      | inr b =>
        change a.val+s=b.val at eq
        exfalso;linarith [a.property.1,b.property.2]
    | inr a =>
      cases b with
      | inl b =>
        change a.val=b.val+s at eq
        exfalso;linarith [a.property.2,b.property.1]
      | inr b => exact congrArg Sum.inr (Subtype.ext eq)
  have sur : Function.Surjective par := by
    intro x
    let q := AddCircle.equivIco (1:ℝ) 0 x.val
    have qu : q.val∈Ico (0:ℝ) 1 := by simpa using q.property
    have eq : (q.val:OrientationCircle)=x.val := AddCircle.coe_equivIco
    rcases (spinCircle_in_cutExterior hp small₁ small₂ qu).mp (eq ▸ x.property) with h|h
    · have ht : q.val-s∈J := ⟨by linarith [h.1],by linarith [h.2]⟩
      refine ⟨Sum.inl ⟨q.val-s,ht⟩,Subtype.ext ?_⟩
      change ((q.val-s+s:ℝ):OrientationCircle)=x.val
      simpa only [sub_add_cancel] using eq
    · exact ⟨Sum.inr ⟨_,h⟩,Subtype.ext eq⟩
  exact ⟨Equiv.ofBijective par ⟨inj,sur⟩,fun _=>rfl,fun _=>rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.selfCrossing_exterior_parameter_equivalence
