import TwoAxisHelicoid.PaperReflectedComponentPropagation
import TwoAxisHelicoid.PaperNormalAxisFixedPoint
import TwoAxisHelicoid.OpenComponentReflectionOrbit

/-! The actual two-axis complement has at most two genuine connected
components. Distinctness of these two components is a separate assertion. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Topology Function

theorem paper_axis_complement_at_most_two_components (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position) :
    ∃ p q : s.carrier, p∈s.axisComplement ∧ q∈s.axisComplement ∧
      s.axisComplement=connectedComponentIn s.axisComplement p∪connectedComponentIn s.axisComplement q := by
  let : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨o,_,_,f,g,origin,_,_,_,_,_,_,fi,gi,fm,gm,_⟩ :=
    paper_coordinate_axes_compactification s horizontal vertical
  obtain ⟨t,tn,p,position⟩ := paper_normal_axis_nonzero_intersection s horizontal vertical
  have fpSame : f p=g p := by
    apply s.closedEmbedding.injective
    rw [fm,gm,position]
    ext j
    fin_cases j <;> simp [halfTurnX,halfTurnZ]
  have hp : p∈s.axisComplement := by
    simp [PaperSurface.axisComplement,position,tn]
  have xf (q : s.carrier) : f q∈s.axisComplement ↔ q∈s.axisComplement := by
    unfold PaperSurface.axisComplement
    simp [fm,halfTurnX]
  have xg (q : s.carrier) : g q∈s.axisComplement ↔ q∈s.axisComplement := by
    unfold PaperSurface.axisComplement
    simp [gm,halfTurnZ]
  have fs : f '' s.axisComplement=s.axisComplement := by
    ext q
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (xf q).mpr hq
    · intro hq
      exact ⟨f q,(xf q).mpr hq,fi q⟩
  have gs : g '' s.axisComplement=s.axisComplement := by
    ext q
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (xg q).mpr hq
    · intro hq
      exact ⟨g q,(xg q).mpr hq,gi q⟩
  let D := connectedComponentIn s.axisComplement p∪connectedComponentIn s.axisComplement (f p)
  have fpin : f p∈s.axisComplement := (xf p).mpr hp
  have orbit := involutions_two_component_orbit_invariant f g fi gi s.axisComplement fs gs p hp fpSame
  have inside : D⊆s.axisComplement := union_subset
    (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
  have nonempty : D.Nonempty := ⟨p,Or.inl (mem_connectedComponentIn hp)⟩
  have op : IsOpen D := s.axisComplement_isOpen.connectedComponentIn.union
    s.axisComplement_isOpen.connectedComponentIn
  have cl : closure D∩s.axisComplement⊆D := by
    rintro q ⟨hq,hqs⟩
    change q∈closure (connectedComponentIn s.axisComplement p∪
      connectedComponentIn s.axisComplement (f p)) at hq
    rw [closure_union] at hq
    rcases hq with hq|hq
    · exact Or.inl (open_connected_component_relatively_closed s.axisComplement
        s.axisComplement_isOpen p ⟨hq,hqs⟩)
    · exact Or.inr (open_connected_component_relatively_closed s.axisComplement
        s.axisComplement_isOpen (f p) ⟨hq,hqs⟩)
  have all := paper_reflection_invariant_component_union_exhausts s horizontal vertical
    o origin f g fi gi fm gm D nonempty inside op cl orbit.1 orbit.2
  exact ⟨p,f p,hp,fpin,all.antisymm inside⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_axis_complement_at_most_two_components
