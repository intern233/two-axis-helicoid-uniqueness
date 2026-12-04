import TwoAxisHelicoid.PaperSpinSaddleTangentSegments
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function
open scoped Topology ContDiff Manifold
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

namespace SpinSmoothSegment
theorem end_eq_of_matches {P Q:SpinSmoothSegment Y} (m:P.Matches Q):P.path P.duration=Q.path 0:=by
  simpa only [add_zero] using m.self_of_nhds

theorem half_support_sub (P:SpinSmoothSegment Y):P.halfSupport⊆P.support:=Set.image_mono Ico_subset_Icc_self

theorem inside_outside_half_disjoint (P:SpinSmoothSegment Y) (Q:Bool→SpinSmoothSegment Y) (k:Bool) (S:Set Y)
    (inside:P.interiorTrace⊆S) (outside:∀m,Disjoint S (Q m).support)
    (prev:(Q k).Matches P) (sep:Disjoint (Q false).support (Q true).support)
    (inj:∀m,InjOn (Q m).path (Icc 0 (Q m).duration)) (m:Bool):
    Disjoint P.halfSupport (Q m).halfSupport :=by
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,eq⟩
  have qs:(Q m).path s∈(Q m).support:=⟨s,⟨hs.1,hs.2.le⟩,rfl⟩
  rcases ht.1.eq_or_lt with z|pos
  · subst t
    have fin:(Q k).path (Q k).duration=P.path 0:=end_eq_of_matches prev
    by_cases same:k=m
    · subst m
      have tt:=inj k ⟨hs.1,hs.2.le⟩ (right_mem_Icc.mpr (Q k).positive.le) (eq.trans fin.symm)
      exact hs.2.ne tt
    · have qq:Disjoint (Q k).support (Q m).support:=by cases k <;> cases m <;> first | exact sep | exact sep.symm | contradiction
      exact disjoint_left.mp qq ⟨(Q k).duration,right_mem_Icc.mpr (Q k).positive.le,fin.trans eq.symm⟩ qs
  · exact disjoint_left.mp (outside m) (inside ⟨t,⟨pos,ht.2⟩,eq.symm⟩) qs

theorem inside_outside_disjoint_other (P:SpinSmoothSegment Y) (Q R:SpinSmoothSegment Y) (S:Set Y)
    (inside:P.interiorTrace⊆S) (outside:Disjoint S R.support) (p₀:Q.Matches P) (p₁:P.Matches Q) (sep:Disjoint Q.support R.support):
    Disjoint P.support R.support :=by
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ hr
  rcases ht.1.eq_or_lt with z|pos
  · subst t;exact disjoint_left.mp sep ⟨Q.duration,right_mem_Icc.mpr Q.positive.le,end_eq_of_matches p₀⟩ hr
  rcases ht.2.eq_or_lt with z|small
  · subst t;exact disjoint_left.mp sep ⟨0,left_mem_Icc.mpr Q.positive.le,(end_eq_of_matches p₁).symm⟩ hr
  · exact disjoint_left.mp outside (inside ⟨t,⟨pos,small⟩,rfl⟩) hr

theorem inside_disjoint_spectators (P Q R:SpinSmoothSegment Y) (S K:Set Y) (inside:P.interiorTrace⊆S)
    (outside:Disjoint S K) (p₀:Q.Matches P) (p₁:P.Matches R) (qk:Disjoint Q.support K) (rk:Disjoint R.support K):
    Disjoint P.support K := by
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ hk
  rcases ht.1.eq_or_lt with z|pos
  · subst t;exact disjoint_left.mp qk ⟨Q.duration,right_mem_Icc.mpr Q.positive.le,end_eq_of_matches p₀⟩ hk
  rcases ht.2.eq_or_lt with z|small
  · subst t;exact disjoint_left.mp rk ⟨0,left_mem_Icc.mpr R.positive.le,(end_eq_of_matches p₁).symm⟩ hk
  · exact disjoint_left.mp outside (inside ⟨t,⟨pos,small⟩,rfl⟩) hk
end SpinSmoothSegment
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinSmoothSegment.inside_outside_half_disjoint
