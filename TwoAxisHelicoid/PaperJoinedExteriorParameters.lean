import TwoAxisHelicoid.PaperSelfCrossingExteriorParameters

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set

def spinPairCircleMap {Y : Type} [TopologicalSpace Y] (u v : C(OrientationCircle,Y)) :
    C(OrientationCircle ⊕ OrientationCircle,Y) := ⟨Sum.elim (⇑u) (⇑v),u.continuous.sumElim v.continuous⟩

def spinLeftCircleTime (t : ℝ) : OrientationCircle ⊕ OrientationCircle := Sum.inl (spinCircleParameter t)
def spinRightCircleTime (t : ℝ) : OrientationCircle ⊕ OrientationCircle := Sum.inr (spinCircleParameter t)

private theorem singleArc_cut {δ x : ℝ} (hp : 0<δ) (small : δ<1/8) (hx : x∈Ico (0:ℝ) 1) :
    (x : OrientationCircle)∉spinCircleParameter '' Ioo (-2*δ) (2*δ) ↔ x∈Icc (2*δ) (1-2*δ) := by
  constructor
  · intro outside
    constructor
    · by_contra! h
      exact outside ⟨x,⟨by linarith [hx.1],h⟩,rfl⟩
    · by_contra! h
      exact outside ⟨x-1,⟨by linarith,by linarith [hx.2]⟩,by
        simpa only [spinCircleParameter,sub_add_cancel] using (AddCircle.coe_add_period (1:ℝ) (x-1)).symm⟩
  · rintro h ⟨t,ht,eq⟩
    have uniq {a : ℝ} (ha : a∈Ico (0:ℝ) 1) (same : (a:OrientationCircle)=x) : a=x :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0) (by simpa using ha) (by simpa using hx)).mp same
    by_cases b : 0≤t
    · have same := uniq (show t∈Ico (0:ℝ) 1 from ⟨b,by linarith [ht.2]⟩) eq
      linarith [ht.2,h.1]
    · have same := uniq (show t+1∈Ico (0:ℝ) 1 from ⟨by linarith [ht.1],by linarith⟩)
          ((AddCircle.coe_add_period (1:ℝ) t).trans eq)
      linarith [ht.1,h.2]

theorem joined_exterior_parameter_equivalence {δ : ℝ} (hp : 0<δ) (small : δ<1/8) :
    let J := Icc (2*δ) (1-2*δ)
    ∃ e : (J ⊕ J) ≃ spinCutExterior spinLeftCircleTime spinRightCircleTime δ,
      (∀ t,(e (Sum.inl t)).val=spinLeftCircleTime t.val) ∧
        (∀ t,(e (Sum.inr t)).val=spinRightCircleTime t.val) := by
  intro J
  let B := spinCutExterior spinLeftCircleTime spinRightCircleTime δ
  let Q := spinCircleParameter '' Ioo (-2*δ) (2*δ)
  have left (z : OrientationCircle) : Sum.inl z∈B ↔ z∉Q := by
    constructor
    · rintro h ⟨t,ht,eq⟩
      exact h (Or.inl ⟨t,ht,congrArg Sum.inl eq⟩)
    · rintro h (⟨t,ht,eq⟩|⟨t,_,eq⟩)
      · exact h ⟨t,ht,Sum.inl.inj eq⟩
      · cases eq
  have right (z : OrientationCircle) : Sum.inr z∈B ↔ z∉Q := by
    constructor
    · rintro h ⟨t,ht,eq⟩
      exact h (Or.inr ⟨t,ht,congrArg Sum.inr eq⟩)
    · rintro h (⟨t,_,eq⟩|⟨t,ht,eq⟩)
      · cases eq
      · exact h ⟨t,ht,Sum.inr.inj eq⟩
  have unit (t : J) : t.val∈Ico (0:ℝ) 1 := ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  have good (t : J) : (t.val:OrientationCircle)∉Q := (singleArc_cut hp small (unit t)).mpr t.property
  let p : J ⊕ J → B := Sum.elim (fun t=>⟨spinLeftCircleTime t.val,(left _).mpr (good t)⟩)
    (fun t=>⟨spinRightCircleTime t.val,(right _).mpr (good t)⟩)
  have uniq (a b : J) (eq : (a.val:OrientationCircle)=b.val) : a=b :=
    Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0)
      (by simpa using unit a) (by simpa using unit b)).mp eq)
  have inj : Function.Injective p := by
    intro a b eq
    have h := congrArg Subtype.val eq
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (uniq a b (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (uniq a b (Sum.inr.inj h))
  have select (z : OrientationCircle) (hz : z∉Q) : ∃ t : J,(t.val : OrientationCircle)=z := by
    let q := AddCircle.equivIco (1:ℝ) 0 z
    have r : q.val ∈ Ico (0:ℝ) 1 := by simpa using q.property
    have eq : (q.val:OrientationCircle)=z := AddCircle.coe_equivIco
    exact ⟨⟨q.val,(singleArc_cut hp small r).mp (eq ▸ hz)⟩,eq⟩
  have sur : Function.Surjective p := by
    rintro ⟨a,h⟩
    rcases a with z|z
    · obtain ⟨t,eq⟩ := select z ((left z).mp h)
      exact ⟨Sum.inl t,Subtype.ext (congrArg Sum.inl eq)⟩
    · obtain ⟨t,eq⟩ := select z ((right z).mp h)
      exact ⟨Sum.inr t,Subtype.ext (congrArg Sum.inr eq)⟩
  exact ⟨Equiv.ofBijective p ⟨inj,sur⟩,fun _=>rfl,fun _=>rfl⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.joined_exterior_parameter_equivalence
