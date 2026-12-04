import TwoAxisHelicoid.PaperResolvedCrossingMultiplicity

/-! Carry arbitrary untouched components through an oriented surgery. The
equivalence keeps all their parameters and all the original fiber multiplicities. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set

def spinSumMap {X Z Y : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    (h : C(Z,Y)) (f : C(X,Y)) : C(Z ⊕ X,Y) := ⟨Sum.elim (⇑h) (⇑f),h.continuous.sumElim f.continuous⟩

theorem spectator_cut_parameter_equivalence {Z X : Type} (i j : ℝ → X) (δ : ℝ) :
    let B := spinCutExterior i j δ
    let C := spinCutExterior (fun t=>Sum.inr (i t) : ℝ → Z ⊕ X) (fun t=>Sum.inr (j t)) δ
    ∃ e : (Z ⊕ B) ≃ C, (∀ t,(e (Sum.inl t)).val=Sum.inl t) ∧
      ∀ t,(e (Sum.inr t)).val=Sum.inr t.val := by
  intro B C
  have left (t : Z) : Sum.inl t∈C := by
    rintro (⟨q,_,eq⟩|⟨q,_,eq⟩) <;> cases eq
  have right (t : X) : Sum.inr t∈C ↔ t∈B := by
    constructor
    · rintro h (⟨q,m,eq⟩|⟨q,m,eq⟩)
      · exact h (Or.inl ⟨q,m,congrArg Sum.inr eq⟩)
      · exact h (Or.inr ⟨q,m,congrArg Sum.inr eq⟩)
    · rintro h (⟨q,m,eq⟩|⟨q,m,eq⟩)
      · exact h (Or.inl ⟨q,m,Sum.inr.inj eq⟩)
      · exact h (Or.inr ⟨q,m,Sum.inr.inj eq⟩)
  let par : Z ⊕ B → C := Sum.elim (fun z=>⟨Sum.inl z,left z⟩) (fun t=>⟨Sum.inr t.val,(right t.val).mpr t.property⟩)
  have inj : Function.Injective par := by
    intro a b h
    have e := congrArg Subtype.val h
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (Sum.inl.inj e)
    · cases e
    · cases e
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj e))
  have sur : Function.Surjective par := by
    rintro ⟨(q|q),h⟩
    · exact ⟨Sum.inl q,Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨q,(right q).mp h⟩,Subtype.ext rfl⟩
  exact ⟨Equiv.ofBijective par ⟨inj,sur⟩,fun _=>rfl,fun _=>rfl⟩

def SpinFiberParam {X X' Y : Type} (A : X→Y) (A' : X'→Y) : Prop :=
  ∃ e : X ≃ X', ∀ x, A x=A' (e x)

theorem SpinFiberParam.multipleImage {X X' Y : Type} {A : X→Y} {A' : X'→Y} (param : SpinFiberParam A A') :
    spinCurveMultipleImage A=spinCurveMultipleImage A' := by
  obtain ⟨e,eq⟩ := param
  ext p
  constructor
  · rintro ⟨a,b,ne,ha,hb⟩
    exact ⟨e a,e b,fun h=>ne (e.injective h),(eq a).symm.trans ha,(eq b).symm.trans hb⟩
  · rintro ⟨a,b,ne,ha,hb⟩
    obtain ⟨s,rfl⟩ := e.surjective a
    obtain ⟨t,rfl⟩ := e.surjective b
    exact ⟨s,t,fun h=>ne (congrArg e h),(eq s).trans ha,(eq t).trans hb⟩

theorem spinFiberParam_with_spectators {A X Z Y : Type} (u : X→Y) (h : Z→Y)
    (i j : ℝ → X) (δ : ℝ) (f g : ℝ→Y) (v : A→Y)
    (equiv : SpinFiberParam v (spinResolvedMap u (spinCutExterior i j δ) f g)) :
    SpinFiberParam (Sum.elim h v) (spinResolvedMap (Sum.elim h u)
      (spinCutExterior (fun t=>Sum.inr (i t)) (fun t=>Sum.inr (j t)) δ) f g) := by
  let B := spinCutExterior i j δ
  let K := Ioo (-1:ℝ) 2 ⊕ Ioo (-1:ℝ) 2
  obtain ⟨a,points⟩ := equiv
  obtain ⟨b,first,second⟩ := spectator_cut_parameter_equivalence (Z:=Z) i j δ
  let e := ((Equiv.sumCongr (Equiv.refl Z) a).trans (Equiv.sumAssoc Z B K).symm).trans (Equiv.sumCongr b (Equiv.refl K))
  refine ⟨e,?_⟩
  intro x
  rcases x with z|t
  · change h z=Sum.elim h u (b (Sum.inl z)).val
    rw [first]
    rfl
  · have eq := points t
    change v t=spinResolvedMap (Sum.elim h u) _ f g
      ((Equiv.sumCongr b (Equiv.refl K)) ((Equiv.sumAssoc Z B K).symm (Sum.inr (a t))))
    rcases ha : a t with c|(c|c)
    · change v t=Sum.elim h u (b (Sum.inr c)).val
      rw [second]
      rw [ha] at eq
      exact eq
    · rw [ha] at eq
      exact eq
    · rw [ha] at eq
      exact eq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinFiberParam_with_spectators
