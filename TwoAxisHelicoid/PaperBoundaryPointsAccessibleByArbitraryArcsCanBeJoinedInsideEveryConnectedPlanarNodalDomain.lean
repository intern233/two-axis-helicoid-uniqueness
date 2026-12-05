import TwoAxisHelicoid.PaperTwoEqualComplexHeightValuesCannotBeJoinedByBothAPositiveAndANegativeNodalArc
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function unitInterval
open scoped Topology

/-- Trimming two intersecting arcs at their first contact retains an
injective arc between their outer endpoints. -/
theorem two_successive_plane_arcs_contain_a_simple_arc_between_their_distinct_endpoints
    {A B:Set Schoenflies.Plane}{p a q:Schoenflies.Plane}
    (left:Schoenflies.IsArcBetween A p a)(right:Schoenflies.IsArcBetween B a q)(different:p≠q):
    ∃C⊆A∪B,Schoenflies.IsArcBetween C p q:=by
  by_cases pb:p∈B
  · obtain ⟨C,cb,curve⟩:=right.isArc.exists_isArcBetween_subset pb right.right_mem different
    exact ⟨C,cb.trans subset_union_right,curve⟩
  obtain ⟨f,fc,fi,img,f0,f1⟩:=left
  let γ:I→Schoenflies.Plane:=fun t=>f t
  have cγ:Continuous γ:=continuousOn_iff_continuous_domRestrict.mp fc
  let S:Set I:=γ ⁻¹' B
  have ks:IsCompact S:=(right.isArc.isClosed.preimage cγ).isCompact
  have first:γ 1∈B:=by change f 1∈B;rw [f1];exact right.left_mem
  obtain ⟨t,tB,mn⟩:=ks.exists_isMinOn (show S.Nonempty from ⟨1,first⟩) continuous_subtype_val.continuousOn
  have tp:0<(t:ℝ):=t.property.1.lt_of_ne (by
    intro eq
    apply pb
    change f t∈B at tB
    rwa [←eq,f0] at tB)
  let T:=f '' Icc (0:ℝ) (t:ℝ)
  have ta:T⊆A:=img ▸ image_mono (Icc_subset_Icc le_rfl t.property.2)
  have arc:Schoenflies.IsArcBetween T p (f t):=by
    simpa only [T,uIcc_of_le tp.le,f0] using Schoenflies.isArcBetween_subarc_of_injOn_I fc fi Schoenflies.zero_mem_I t.property tp.ne
  by_cases eq:f t=q
  · exact ⟨T,ta.trans subset_union_left,eq ▸ arc⟩
  obtain ⟨L,lb,jump⟩:=right.isArc.exists_isArcBetween_subset tB right.right_mem eq
  refine ⟨T∪L,union_subset (ta.trans subset_union_left) (lb.trans subset_union_right),arc.concatenate jump ?_⟩
  rintro x ⟨j,jt,rfl⟩ xL
  have valid:j∈I:=⟨jt.1,jt.2.trans t.property.2⟩
  have visit:(⟨j,valid⟩:I)∈S:=lb xL
  have lower:=mn visit
  exact congrArg f (le_antisymm jt.2 lower)

/-- Two accessible boundary points of a connected planar open set are
joined by a genuine arc whose interior stays in that set. Accessibility
is by arbitrary simple arcs, which is invariant under all parameter
homeomorphisms. -/
theorem two_arc_accessible_points_of_a_connected_open_plane_domain_admit_a_joining_interior_arc
    {U:Set Schoenflies.Plane}(op:IsOpen U)(conn:IsPreconnected U){p q:Schoenflies.Plane}(diff:p≠q)
    (acc:∀x∈({p,q}:Set Schoenflies.Plane),∃a∈U,∃A:Set Schoenflies.Plane,
      Schoenflies.IsArcBetween A x a ∧ A\{x}⊆U):
    ∃C:Set Schoenflies.Plane,Schoenflies.IsArcBetween C p q ∧ C\{p,q}⊆U:=by
  obtain ⟨a,au,A,arcA,armA⟩:=acc p (mem_insert _ _)
  obtain ⟨b,bu,B,arcB,armB⟩:=acc q (mem_insert_of_mem _ (mem_singleton _))
  by_cases aq:a=q
  · exact ⟨A,aq ▸ arcA,fun x hx=>armA ⟨hx.1,fun xp=>hx.2 (Or.inl xp)⟩⟩
  by_cases ab:a=b
  · obtain ⟨C,sub,arc⟩:=two_successive_plane_arcs_contain_a_simple_arc_between_their_distinct_endpoints arcA (ab ▸ arcB.reverse) diff
    refine ⟨C,arc,?_⟩
    intro x hx
    rcases sub hx.1 with ha|hb
    · exact armA ⟨ha,fun xp=>hx.2 (Or.inl xp)⟩
    · exact armB ⟨hb,fun xq=>hx.2 (Or.inr xq)⟩
  obtain ⟨J,_,join,within⟩:=Schoenflies.exists_simple_arc_of_polyAccessible op conn ab (Schoenflies.polyAccessible_of_mem au) (Schoenflies.polyAccessible_of_mem bu)
  have jin:J⊆U:=by
    intro z zj
    by_cases endpt:z∈({a,b}:Set Schoenflies.Plane)
    · rcases endpt with rfl|rfl <;> assumption
    · exact within ⟨zj,endpt⟩
  by_cases pb:p=b
  · obtain ⟨C,sub,arc⟩:=arcB.isArc.exists_isArcBetween_subset (pb ▸ arcB.right_mem) arcB.left_mem diff
    exact ⟨C,arc,fun x hx=>armB ⟨sub hx.1,fun xq=>hx.2 (Or.inr xq)⟩⟩
  obtain ⟨D,ds,arcD⟩:=two_successive_plane_arcs_contain_a_simple_arc_between_their_distinct_endpoints arcA join pb
  obtain ⟨C,cs,arc⟩:=two_successive_plane_arcs_contain_a_simple_arc_between_their_distinct_endpoints arcD arcB.reverse diff
  refine ⟨C,arc,?_⟩
  intro z hz
  rcases cs hz.1 with hd|hb
  · rcases ds hd with ha|hj
    · exact armA ⟨ha,fun zp=>hz.2 (Or.inl zp)⟩
    · exact jin hj
  · exact armB ⟨hb,fun zq=>hz.2 (Or.inr zq)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_successive_plane_arcs_contain_a_simple_arc_between_their_distinct_endpoints
#print axioms TwoAxisHelicoid.Paper.two_arc_accessible_points_of_a_connected_open_plane_domain_admit_a_joining_interior_arc
