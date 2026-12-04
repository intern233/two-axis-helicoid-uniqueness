import TwoAxisHelicoid.PaperSpinPuncturedSurfaceNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
variable {Y:Type} [TopologicalSpace Y] [T1Space Y] [ChartedSpace ℂ Y]

omit [T1Space Y] [ChartedSpace ℂ Y] in
/-- If two disjoint open colors cover a punctured domain and one color
contains the entire punctured patch, only that color can be nonempty. -/
private theorem spin_puncture_color_forced {U N A B:Set Y} {p:Y}
    (pre:IsPreconnected U) (pu:p∈U) (opN:IsOpen N) (pn:p∈N)
    (opA:IsOpen A) (opB:IsOpen B) (dis:Disjoint A B) (bp:p∉B)
    (cover:U \ {p}⊆A∪B) (localColor:N \ {p}⊆A) (other:(U∩B).Nonempty):False := by
  have apart:Disjoint (A∪N) B:=by
    apply Set.disjoint_left.mpr
    rintro x (xa|xn) xb
    · exact Set.disjoint_left.mp dis xa xb
    · by_cases eq:x=p
      · exact bp (eq ▸ xb)
      · exact Set.disjoint_left.mp dis (localColor ⟨xn,eq⟩) xb
  have total:U⊆(A∪N)∪B:=by
    intro x xu
    by_cases eq:x=p
    · exact Or.inl (Or.inr (eq.symm ▸ pn))
    · rcases cover ⟨xu,eq⟩ with a|b
      · exact Or.inl (Or.inl a)
      · exact Or.inr b
  have all:U⊆B:=pre.subset_right_of_subset_union (opA.union opN) opB apart total other
  exact bp (all pu)

theorem spin_connected_domain_delete_point (U:Set Y) (op:IsOpen U) (pre:IsPreconnected U) (p:Y):
    IsPreconnected (U \ {p}) := by
  classical
  by_cases pu:p∈U
  · obtain ⟨N,opN,pn,nu,cn⟩:=spin_punctured_coordinate_patch U op p pu
    let R:=U \ {p}
    have ro:IsOpen R:=op.sdiff isClosed_singleton
    intro a b oa ob cover ra rb
    by_contra bad
    let A:=R∩a
    let B:=R∩b
    have opa:IsOpen A:=ro.inter oa
    have opb:IsOpen B:=ro.inter ob
    have dis:Disjoint A B:=Set.disjoint_left.mpr (fun x xa xb=>bad ⟨x,xa.1,xa.2,xb.2⟩)
    have total:R⊆A∪B:=by
      intro x hx
      rcases cover hx with l|r
      · exact Or.inl ⟨hx,l⟩
      · exact Or.inr ⟨hx,r⟩
    have nsub:N \ {p}⊆R:=fun _ h=>⟨nu h.1,h.2⟩
    have coverN:(N \ {p})⊆A∪B:=nsub.trans total
    have na:p∉A:=fun h=>h.1.2 rfl
    have nb:p∉B:=fun h=>h.1.2 rfl
    by_cases has:((N \ {p}) ∩ A).Nonempty
    · have color:N \ {p}⊆A:=cn.subset_left_of_subset_union opa opb dis coverN has
      obtain ⟨q,qr,qb⟩:=rb
      exact spin_puncture_color_forced pre pu opN pn opa opb dis nb total color ⟨q,qr.1,qr,qb⟩
    · have color:N \ {p}⊆B:=by
        intro q h
        exact (coverN h).resolve_left (fun k=>has ⟨q,h,k⟩)
      obtain ⟨q,qr,qa⟩:=ra
      exact spin_puncture_color_forced pre pu opN pn opb opa dis.symm na
        (by simpa only [union_comm B A] using total) color ⟨q,qr.1,qr,qa⟩
  · have eq:U \ {p}=U:=by ext x;constructor <;> intro h;exact h.1;exact ⟨h,fun e=>pu (e ▸ h)⟩
    rwa [eq]

theorem spin_connected_domain_delete_finite (U:Set Y) (op:IsOpen U) (pre:IsPreconnected U) (A:Finset Y):
    IsPreconnected (U \ (A:Set Y)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using pre
  | @insert a S _ ih =>
    have before:IsOpen (U \ (S:Set Y)):=op.sdiff S.finite_toSet.isClosed
    have eq:U \ ((insert a S:Finset Y):Set Y)=(U \ (S:Set Y)) \ {a}:=by
      ext x
      simp [and_assoc,and_comm]
    rw [eq]
    exact spin_connected_domain_delete_point _ before ih a

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_connected_domain_delete_finite
