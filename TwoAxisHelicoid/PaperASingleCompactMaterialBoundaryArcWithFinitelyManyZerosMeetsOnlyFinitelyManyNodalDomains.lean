import TwoAxisHelicoid.PaperARealMaterialNodalComponentRetainsTheFullAngularLipschitzEstimateWhenClippedToZero
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology unitInterval

/-- Code a positive point on a compact ordered arc by the zeros at or to
its left. Equal codes are joined by a wholly positive arc, so finite
zeros give finitely many actual ambient positive components. -/
theorem a_material_boundary_arc_with_finitely_many_zeros_meets_only_finitely_many_positive_components
    {M:Type*}[TopologicalSpace M](h:M→ℝ)(g:unitInterval→M)(cg:Continuous g)
    (ch:Continuous (h ∘ g))(zeros:{t:unitInterval|h (g t)=0}.Finite):
    (((fun t:unitInterval=>connectedComponentIn {p:M|0<h p} (g t)) '' {t|0<h (g t)}):Set (Set M)).Finite:=by
  classical
  let Z:= {t:unitInterval|h (g t)=0}
  let _ : Fintype Z:=zeros.fintype
  let T:={t:unitInterval|0<h (g t)}
  let code:=fun a:T=>{z:Z|(z:unitInterval)≤a.val}
  let U:Set M:={p|0<h p}
  let F:=fun a:T=>connectedComponentIn U (g a.val)
  have before(a b:T)(ab:a.val≤b.val)(same:code a=code b):F a=F b:=by
    have seg:∀z∈Icc a.val b.val,0<h (g z):=by
      intro z hz
      by_contra! low
      obtain ⟨v,hv,zero⟩:=isPreconnected_Icc.intermediate_value hz (left_mem_Icc.mpr ab) ch.continuousOn (show (0:ℝ)∈Icc ((h ∘ g) z) ((h ∘ g) a.val) from ⟨low,a.property.le⟩)
      let e:Z:=⟨v,zero⟩
      have eb:e∈code b:=hv.2
      have ea:e∈code a:=same ▸ eb
      have eq:v=a.val:=le_antisymm ea hv.1
      exact a.property.ne' (eq ▸ zero)
    have live:IsPreconnected (g '' Icc a.val b.val):=isPreconnected_Icc.image _ cg.continuousOn
    have sub:(g '' Icc a.val b.val)⊆U:=by rintro _ ⟨z,hz,rfl⟩;exact seg z hz
    exact connectedComponentIn_eq ((live.subset_connectedComponentIn (mem_image_of_mem g (left_mem_Icc.mpr ab)) sub) (mem_image_of_mem g (right_mem_Icc.mpr ab)))
  have same(a b:T)(eq:code a=code b):F a=F b:=by
    rcases le_total a.val b.val with ab|ba
    · exact before a b ab eq
    · exact (before b a ba eq.symm).symm
  let select:=fun c:Set Z=>if v:∃a:T,code a=c then F v.choose else ∅
  apply (finite_range select).subset
  rintro _ ⟨t,ht,rfl⟩
  let a:T:=⟨t,ht⟩
  refine ⟨code a,?_⟩
  have nonempty:∃b:T,code b=code a:=⟨a,rfl⟩
  change select (code a)=F a
  dsimp only [select];rw [dite_eq_left nonempty]
  exact same _ _ nonempty.choose_spec

/-- A boundary that is all positive, or has no positive point, contributes
at most one actual positive component. -/
theorem a_connected_material_edge_with_one_sign_meets_at_most_one_positive_component
    {J M:Type*}[TopologicalSpace J][PreconnectedSpace J][TopologicalSpace M]
    (h:M→ℝ)(f:J→M)(cf:Continuous f)(sg:(∀i,0<h (f i)) ∨ (∀i,h (f i)≤0)):
    (((fun i=>connectedComponentIn {p:M|0<h p} (f i)) '' {i|0<h (f i)}):Set (Set M)).Finite:=by
  rcases sg with pos|nonpos
  · by_cases e:Nonempty J
    · let i:=e.some
      apply (finite_singleton (connectedComponentIn {p:M|0<h p} (f i))).subset
      rintro _ ⟨j,_,rfl⟩
      have sub:range f⊆{p:M|0<h p}:=by rintro _ ⟨t,rfl⟩;exact pos t
      exact ((connectedComponentIn_eq (((isPreconnected_range cf).subset_connectedComponentIn (mem_range_self i) sub) (mem_range_self j)))).symm
    · apply finite_empty.subset
      rintro _ ⟨j,_,_⟩; exact (e ⟨j⟩).elim
  · apply finite_empty.subset
    rintro _ ⟨j,hj,_⟩
    exact (not_lt_of_ge (nonpos j) hj).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_material_boundary_arc_with_finitely_many_zeros_meets_only_finitely_many_positive_components
#print axioms TwoAxisHelicoid.Paper.a_connected_material_edge_with_one_sign_meets_at_most_one_positive_component
