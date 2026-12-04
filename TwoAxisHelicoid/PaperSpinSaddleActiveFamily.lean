import TwoAxisHelicoid.PaperSpinSaddleActualOddDefect
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function CategoryTheory
open scoped Topology ContDiff Manifold BigOperators
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_active_family_of_exact_saddle_partition (H Q:Bool→SpinSmoothSegment Y) (cross:Bool) (F S T:Set Y)
    (enter:∀n,(H n).Matches (Q n)) (exit:∀n,(Q n).Matches (H (if cross then !n else n)))
    (complete:F∩S=(H false).interiorTrace∪(H true).interiorTrace)
    (exterior:F \ S=T∪((Q false).support∪(Q true).support))
    (untouched:Disjoint T ((Q false).support∪(Q true).support)) (subset:∀n,(H n).support⊆F)
    (hi:∀n,InjOn (H n).path (Icc 0 (H n).duration)) (qi:∀n,InjOn (Q n).path (Icc 0 (Q n).duration))
    (hh:Disjoint (H false).support (H true).support) (qq:Disjoint (Q false).support (Q true).support):
    ∃(J:Type) (_:Fintype J) (u:J→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart u ∧
      Disjoint T (⋃j,range (u j).curve.map) ∧ F=T∪(⋃j,range (u j).curve.map) ∧
      (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1 (∑j,(u j).curve.tangentClass)=
        ((H false).tangentEdge+(Q false).tangentEdge)+((H true).tangentEdge+(Q true).tangentEdge) ∧
      (Fintype.card J:ZMod 2)=if cross then 1 else 0 :=by
  have int (n:Bool):(H n).interiorTrace⊆S:=by
    have sub:((H false).interiorTrace∪(H true).interiorTrace)⊆S:=complete ▸ inter_subset_right
    cases n;exact subset_union_left.trans sub;exact subset_union_right.trans sub
  have ex:T∪((Q false).support∪(Q true).support)⊆F \ S:=exterior.symm.subset
  have qe (n:Bool) : (Q n).support⊆(Q false).support∪(Q true).support:=by cases n;exact subset_union_left;exact subset_union_right
  have qfull (n:Bool):(Q n).support⊆F \ S:=(qe n).trans (subset_union_right.trans ex)
  have out (n:Bool):Disjoint S (Q n).support:=disjoint_left.mpr (fun _ ins hq=>(qfull n hq).2 ins)
  have ts:Disjoint S T:=disjoint_left.mpr (fun _ ins ht=>(ex (Or.inl ht)).2 ins)
  have tq (n:Bool):Disjoint (Q n).support T:=(untouched.mono_right (qe n)).symm
  have th (n:Bool):Disjoint (H n).support T:=by
    let k:=if cross then !n else n
    have prev:(Q k).Matches (H n):=by have w:=exit k;cases cross <;> cases n <;> exact w
    exact SpinSmoothSegment.inside_disjoint_spectators (H n) (Q k) (Q n) S T (int n) ts prev (enter n) (tq k) (tq n)
  obtain ⟨J,ff,u,apart,img,edge,card⟩:=spin_saddle_segment_cycles H Q cross S enter exit int out hi qi hh qq
  refine ⟨J,ff,u,apart,?_,?_,edge,card⟩
  · rw [img]
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨(th _).symm,(tq _).symm⟩,disjoint_union_right.mpr ⟨(th _).symm,(tq _).symm⟩⟩
  · rw [img];ext x;constructor
    · intro xf
      by_cases xs:x∈S
      · have trace:=complete.subset ⟨xf,xs⟩
        have inc (n:Bool):(H n).interiorTrace⊆(H n).support:=Set.image_mono Ioo_subset_Icc_self
        exact Or.inr (trace.elim (fun l=>Or.inl (Or.inl (inc false l))) (fun r=>Or.inr (Or.inl (inc true r))))
      · have outer:=exterior.subset ⟨xf,xs⟩
        rcases outer with t|(q|r)
        · exact Or.inl t
        · exact Or.inr (Or.inl (Or.inr q))
        · exact Or.inr (Or.inr (Or.inr r))
    · rintro (t|((h|q)|(g|r)))
      · exact (ex (Or.inl t)).1
      · exact subset false h
      · exact (qfull false q).1
      · exact subset true g
      · exact (qfull true r).1
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_active_family_of_exact_saddle_partition
