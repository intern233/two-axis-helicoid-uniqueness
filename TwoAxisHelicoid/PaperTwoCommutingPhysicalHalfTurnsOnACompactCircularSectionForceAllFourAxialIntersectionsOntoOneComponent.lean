import TwoAxisHelicoid.PaperANegativeDegreeActionOnATrueCompactCylindricalSectionHasTwoDifferentFixedPoints
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology
/-- For a circular component of the physical cylinder section, one reflection
fixes the given point and its opposite. The half-turn swapping the two is
free, so its product with that reflection has degree minus one and fixes
two further points of the very same component. -/
theorem a_circular_component_with_axial_reflection_and_free_half_turn_contains_the_other_two_fixed_points
    {T:Type*}[TopologicalSpace T](p:T)(A R:T≃ₜT)
    (ai:Involutive A)(ri:Involutive R)(ap:A p=p)(free:∀q,R q≠q)
    (limited:∀q,A q=q → q=p ∨ q=R p)(E:OrientationCircle≃ₜconnectedComponent p):
    R p∈connectedComponent p ∧ ∃u∈connectedComponent p,∃v∈connectedComponent p,
      u≠v ∧ A (R u)=u ∧ A (R v)=v:=by
  let C:=connectedComponent p
  have base:p∈C:=mem_connectedComponent
  let t:Ioo (0:ℝ) 1→OrientationCircle:=fun z=>((z:ℝ):OrientationCircle)
  have ti:Injective t:=by
    intro z w eq
    apply Subtype.ext
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) (a:=0) (by simpa only [zero_add] using Ioo_subset_Ico_self z.property) (by simpa only [zero_add] using Ioo_subset_Ico_self w.property)).mp eq
  let _:Infinite (Ioo (0:ℝ) 1):=infinite_coe_iff.mpr (Ioo_infinite zero_lt_one)
  let _:Infinite OrientationCircle:=Infinite.of_injective t ti
  let _:Infinite C:=Infinite.of_injective E E.injective
  have ic:C.Infinite:=infinite_coe_iff.mp inferInstance
  obtain ⟨m,mc,off⟩:=ic.exists_notMem_finite ((finite_singleton (R p)).insert p)
  have moved:A m≠m:=by
    intro eq
    exact off ((limited m eq).elim (fun v=>Or.inl v) (fun v=>Or.inr v))
  have stable(H:T≃ₜT)(inv:Involutive H)(hp:H p∈C):∀q,q∈C ↔ H q∈C:=by
    have fwd(q:T)(hq:q∈C):H q∈C:=by
      have mem:=H.continuous.mapsTo_connectedComponent p hq
      rwa [←connectedComponent_eq hp] at mem
    exact fun q=>⟨fwd q,fun e=>(inv q) ▸ fwd (H q) e⟩
  let H:=A.subtype (stable A ai (ap.symm ▸ base))
  let F:=E.trans (H.trans E.symm)
  have ef(x:OrientationCircle):((E (F x)):T)=A (E x):=by
    change ((E (E.symm (H (E x)))):T)=_
    rw [E.apply_symm_apply];rfl
  have ff(x:OrientationCircle):F x=x ↔ A (E x)=E x:=by
    constructor
    · intro eq;rw [←ef,eq]
    · intro eq;apply E.injective;apply Subtype.ext;rw [ef,eq]
  have ci:Involutive F:=by
    intro q;apply E.injective;apply Subtype.ext;rw [ef,ef,ai]
  have cp:F (E.symm ⟨p,base⟩)=E.symm ⟨p,base⟩:= (ff _).mpr (by rw [E.apply_symm_apply];exact ap)
  have cn:(F:OrientationCircle→OrientationCircle)≠id:=by
    intro eq;apply moved
    have fixed: F (E.symm ⟨m,mc⟩)=E.symm ⟨m,mc⟩:=congrFun eq _
    simpa only [E.apply_symm_apply] using (ff _).mp fixed
  have negative:=orientationCircle_nontrivial_fixed_involution_degree F ci cp cn
  obtain ⟨v,w,diff,hv,hw⟩:=a_degree_minus_one_circle_map_has_at_least_two_distinct_fixed_points negative
  have other:R p∈C:=by
    rcases limited (E v) ((ff _).mp hv) with ep|ep
    · rcases limited (E w) ((ff _).mp hw) with wp|wp
      · exact (diff (E.injective (Subtype.ext (ep.trans wp.symm)))).elim
      · exact wp ▸ (E w).property
    · exact ep ▸ (E v).property
  let K:=R.subtype (stable R ri other)
  let G:=E.trans (K.trans E.symm)
  have eg(x:OrientationCircle):((E (G x)):T)=R (E x):=by
    change ((E (E.symm (K (E x)))):T)=_
    rw [E.apply_symm_apply];rfl
  have pos:HasOrientationCircleDegree G 1:=by
    obtain ⟨n,sign,deg⟩:=orientationCircle_homeomorphism_degree G
    rcases sign with rfl|rfl
    · exact deg
    · obtain ⟨q,_,_,fix,_⟩:=a_degree_minus_one_circle_map_has_at_least_two_distinct_fixed_points deg
      exact (free (E q) (by rw [←eg,fix])).elim
  have neg:HasOrientationCircleDegree (F ∘ G) (-1):=by simpa using negative.comp pos
  obtain ⟨u,v,ne,fu,fv⟩:=a_degree_minus_one_circle_map_has_at_least_two_distinct_fixed_points neg
  have push(q:OrientationCircle)(fix:(F ∘ G) q=q):A (R (E q))=E q:=by
    rw [←eg,←ef];exact congrArg (fun q:OrientationCircle=>((E q):T)) fix
  exact ⟨other,E u,(E u).property,E v,(E v).property,fun eq=>ne (E.injective (Subtype.ext eq)),push u fu,push v fv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_circular_component_with_axial_reflection_and_free_half_turn_contains_the_other_two_fixed_points
