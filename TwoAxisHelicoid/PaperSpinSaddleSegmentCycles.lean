import TwoAxisHelicoid.PaperSpinSegmentTraceSeparation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function CategoryTheory
open scoped Topology ContDiff Manifold BigOperators
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

def spinActiveSegmentSupport (H Q:Bool→SpinSmoothSegment Y):Set Y :=
  (H false).support ∪ (Q false).support ∪ ((H true).support ∪ (Q true).support)

theorem spin_saddle_segment_cycles (H Q:Bool→SpinSmoothSegment Y) (cross:Bool) (S:Set Y)
    (enter:∀n,(H n).Matches (Q n)) (exit:∀n,(Q n).Matches (H (if cross then !n else n)))
    (hin:∀n,(H n).interiorTrace⊆S) (qout:∀n,Disjoint S (Q n).support)
    (hi:∀n,InjOn (H n).path (Icc 0 (H n).duration)) (qi:∀n,InjOn (Q n).path (Icc 0 (Q n).duration))
    (hh:Disjoint (H false).support (H true).support) (qq:Disjoint (Q false).support (Q true).support):
    ∃(J:Type) (_:Fintype J) (u:J→SpinEmbeddedCircle Y),spinEmbeddedFamilyApart u ∧
      (⋃j,range (u j).curve.map)=spinActiveSegmentSupport H Q ∧
      (geometricSingularComplex (SurfaceNonzeroTangent Y)).homologyι 1 (∑j,(u j).curve.tangentClass)=
        ((H false).tangentEdge+(Q false).tangentEdge)+((H true).tangentEdge+(Q true).tangentEdge) ∧
      (Fintype.card J:ZMod 2)=if cross then 1 else 0 :=by
  classical
  have sh (n:Bool):(H n).simple:=(hi n).mono Ico_subset_Icc_self
  have sq (n:Bool):(Q n).simple:=(qi n).mono Ico_subset_Icc_self
  have half (n m:Bool):Disjoint (H n).halfSupport (Q m).halfSupport:=by
    let k:=if cross then !n else n
    have back:(Q k).Matches (H n):=by have e:=exit k;cases cross <;> cases n <;> exact e
    exact SpinSmoothSegment.inside_outside_half_disjoint _ Q k S (hin n) qout back qq qi m
  cases cross
  · choose u img edge using fun n=>(H n).two_segment_circle (Q n) (enter n) (exit n) (sh n) (sq n) (half n n)
    have hq:Disjoint (H false).support (Q true).support:=SpinSmoothSegment.inside_outside_disjoint_other _ _ _ S (hin false) (qout true) (exit false) (enter false) qq
    have qh:Disjoint (Q false).support (H true).support:=(SpinSmoothSegment.inside_outside_disjoint_other _ _ _ S (hin true) (qout false) (exit true) (enter true) qq.symm).symm
    have pair:Disjoint (range (u false).curve.map) (range (u true).curve.map):=by
      rw [img,img]
      exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hh,hq⟩,disjoint_union_right.mpr ⟨qh,qq⟩⟩
    refine ⟨Bool,inferInstance,u,?_,?_,?_,?_⟩
    · rintro i j ij;cases i <;> cases j <;> first | exact pair | exact pair.symm | contradiction
    · ext y;constructor
      · intro hy
        obtain ⟨n,hn⟩:=mem_iUnion.mp hy
        cases n
        · exact Or.inl ((img false).subset hn)
        · exact Or.inr ((img true).subset hn)
      · rintro (l|r)
        · exact mem_iUnion.mpr ⟨false,(img false).symm.subset l⟩
        · exact mem_iUnion.mpr ⟨true,(img true).symm.subset r⟩
    · simp only [Fintype.sum_bool,map_add,edge];abel
    · decide
  · have hhs:=hh.mono (H false).half_support_sub (H true).half_support_sub
    have qqs:=qq.mono (Q false).half_support_sub (Q true).half_support_sub
    obtain ⟨u,h,e⟩:=(H false).four_segment_circle (Q false) (H true) (Q true) (enter false) (exit false) (enter true) (exit true)
      (sh false) (sq false) (sh true) (sq true) (half false false) hhs (half false true) (half true false).symm qqs (half true true)
    refine ⟨Unit,inferInstance,fun _=>u,fun _ _ bad=>False.elim (bad (Subsingleton.elim ..)),?_,?_,?_⟩
    · simpa only [iUnion_const,spinActiveSegmentSupport] using h
    · simpa only [Finset.univ_unique,Finset.sum_singleton] using e
    · decide
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_segment_cycles
