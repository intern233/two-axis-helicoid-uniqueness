import TwoAxisHelicoid.PaperSpinSaddleExteriorArc
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function

theorem spin_oriented_circle_parameterization {X:Type*} (u:OrientationCircle→X) (iu:Injective u) (a:ℝ):
    let U:=fun t:ℝ=>u (t:OrientationCircle)
    U '' Ioc a (a+1)=range u ∧ InjOn U (Ioc a (a+1)) := by
  intro U
  refine ⟨Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨t,_,rfl⟩;exact ⟨(t:OrientationCircle),rfl⟩
  · rintro _ ⟨q,rfl⟩
    let t:=AddCircle.equivIoc 1 a q
    exact ⟨t.val,t.property,congrArg u (AddCircle.coe_equivIoc (a:=a) (y:=q))⟩
  · intro x hx y hy eq
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a:=a) (p:=1) hx hy).mp (iu eq)

theorem spin_cut_one_embedded_circle {X:Type*} (u:OrientationCircle→X) (iu:Injective u) {a b:ℝ} (ab:a<b) (short:b<a+1):
    let U:=fun t:ℝ=>u (t:OrientationCircle)
    range u \ (U '' Ioo a b)=U '' Icc b (a+1) := by
  intro U
  obtain ⟨cover,inj⟩:=spin_oriented_circle_parameterization u iu a
  ext x;constructor
  · rintro ⟨inU,no⟩
    obtain ⟨t,ht,hit⟩:=cover.symm.subset inU
    refine ⟨t,⟨le_of_not_gt (fun bad=>no ⟨t,⟨ht.1,bad⟩,hit⟩),ht.2⟩,hit⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨(t:OrientationCircle),rfl⟩,?_⟩
    rintro ⟨s,hs,eq⟩
    have same:=inj (show s∈Ioc a (a+1) from ⟨hs.1,(hs.2.trans short).le⟩) ⟨ab.trans_le ht.1,ht.2⟩ eq
    linarith [ht.1,hs.2]

theorem spin_cut_two_embedded_arcs {X:Type*} (u:OrientationCircle→X) (iu:Injective u)
    {a b c d:ℝ} (ab:a<b) (bc:b<c) (cd:c<d) (short:d<a+1):
    let U:=fun t:ℝ=>u (t:OrientationCircle)
    range u \ ((U '' Ioo a b)∪(U '' Ioo c d))=(U '' Icc b c)∪(U '' Icc d (a+1)) ∧
      Disjoint (U '' Icc b c) (U '' Icc d (a+1)) := by
  intro U
  obtain ⟨cover,inj⟩:=spin_oriented_circle_parameterization u iu a
  have in₁ (t:ℝ) (ht:t∈Ioo a b):t∈Ioc a (a+1):=⟨ht.1,(ht.2.trans (bc.trans (cd.trans short))).le⟩
  have in₂ (t:ℝ) (ht:t∈Ioo c d):t∈Ioc a (a+1):=⟨(ab.trans bc).trans ht.1,(ht.2.trans short).le⟩
  have out₁ (t:ℝ) (ht:t∈Icc b c):t∈Ioc a (a+1):=⟨ab.trans_le ht.1,ht.2.trans (cd.trans short).le⟩
  have out₂ (t:ℝ) (ht:t∈Icc d (a+1)):t∈Ioc a (a+1):=⟨((ab.trans bc).trans cd).trans_le ht.1,ht.2⟩
  constructor
  · ext x;constructor
    · rintro ⟨inU,no⟩
      obtain ⟨t,ht,hit⟩:=cover.symm.subset inU
      have bt:b≤t:=le_of_not_gt (fun bad=>no (Or.inl ⟨t,⟨ht.1,bad⟩,hit⟩))
      by_cases tc:t≤c
      · exact Or.inl ⟨t,⟨bt,tc⟩,hit⟩
      · have dt:d≤t:=le_of_not_gt (fun bad=>no (Or.inr ⟨t,⟨lt_of_not_ge tc,bad⟩,hit⟩))
        exact Or.inr ⟨t,⟨dt,ht.2⟩,hit⟩
    · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
      · refine ⟨⟨(t:OrientationCircle),rfl⟩,?_⟩
        rintro (⟨s,hs,eq⟩|⟨s,hs,eq⟩)
        · have same:=inj (in₁ _ hs) (out₁ _ ht) eq;linarith [hs.2,ht.1]
        · have same:=inj (in₂ _ hs) (out₁ _ ht) eq;linarith [hs.1,ht.2]
      · refine ⟨⟨(t:OrientationCircle),rfl⟩,?_⟩
        rintro (⟨s,hs,eq⟩|⟨s,hs,eq⟩)
        · have same:=inj (in₁ _ hs) (out₂ _ ht) eq;linarith [hs.2,ht.1]
        · have same:=inj (in₂ _ hs) (out₂ _ ht) eq;linarith [hs.2,ht.1]
  · apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,eq⟩
    have same:=inj (out₂ _ hs) (out₁ _ ht) eq
    linarith [hs.1,ht.2]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_cut_one_embedded_circle
#print axioms TwoAxisHelicoid.Paper.spin_cut_two_embedded_arcs
