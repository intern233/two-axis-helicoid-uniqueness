import TwoAxisHelicoid.PaperAxisNeighborhoodSides
import TwoAxisHelicoid.PaperFinitePunctureConnectivity
import TwoAxisHelicoid.PaperAxisComplementPlanar
import TwoAxisHelicoid.ReflectedComponentPropagation

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Topology Function

theorem paper_reflection_invariant_component_union_exhausts (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position)
    (o : s.carrier) (origin : s.position o=0)
    (f g : s.carrier ≃ₜ s.carrier) (fi : Involutive f) (gi : Involutive g)
    (fm : ∀ p, s.position (f p)=halfTurnX (s.position p))
    (gm : ∀ p, s.position (g p)=halfTurnZ (s.position p))
    (D : Set s.carrier) (nonempty : D.Nonempty) (inside : D⊆s.axisComplement)
    (openD : IsOpen D) (relClosed : closure D∩s.axisComplement⊆D)
    (fD : f '' D=D) (gD : g '' D=D) : s.axisComplement⊆D := by
  let W := ({o} : Set s.carrier)ᶜ
  have coord (j : Fin 3) : Continuous (fun p => s.position p j) :=
    (continuous_apply j).comp s.closedEmbedding.continuous
  let X : Set s.carrier := {q | s.position q 1=0 ∧ s.position q 2=0}
  let Z : Set s.carrier := {q | s.position q 0=0 ∧ s.position q 1=0}
  have closedX : IsClosed X := (isClosed_eq (coord 1) continuous_const).inter
    (isClosed_eq (coord 2) continuous_const)
  have closedZ : IsClosed Z := (isClosed_eq (coord 0) continuous_const).inter
    (isClosed_eq (coord 1) continuous_const)
  have common (q : s.carrier) (xq : q∈X) (zq : q∈Z) : q=o := by
    apply s.closedEmbedding.injective
    rw [origin]
    ext j
    fin_cases j
    · exact zq.1
    · exact xq.1
    · exact xq.2
  have outsideOrigin : s.axisComplement⊆W := by
    intro p hp equal
    have po : p=o := equal
    subst p
    apply hp.1
    rw [origin]
    exact ⟨rfl,rfl⟩
  apply reflection_invariant_component_union_exhausts W s.axisComplement D
    (s.complement_point_connected o) outsideOrigin nonempty inside openD relClosed
  intro p wp sp
  by_cases xp : p∈X
  · have zp : p∈Zᶜ := fun zp => wp (common p xp zp)
    have position : s.position p=![s.position p 0,0,0] := by
      ext j
      fin_cases j <;> simp [xp.1,xp.2]
    obtain ⟨U,A,B,ou,pu,_,_,ca,cb,_,partition,_,ab,ba,uv,dense⟩ :=
      paper_horizontal_axis_local_sides_in_neighborhood s horizontal f fi fm
        p (s.position p 0) position Zᶜ closedZ.isOpen_compl zp
    refine ⟨U,A,B,f,ou,pu,ca,cb,?_,dense,fD,ab,ba⟩
    rw [← partition]
    ext q
    constructor
    · rintro ⟨u,h⟩
      exact ⟨u,h.1⟩
    · rintro ⟨u,h⟩
      exact ⟨u,h,uv u⟩
  · have zp : p∈Z := by
      by_contra nz
      exact sp ⟨xp,nz⟩
    have position : s.position p=![0,0,s.position p 2] := by
      ext j
      fin_cases j <;> simp [zp.1,zp.2]
    obtain ⟨U,A,B,ou,pu,_,_,ca,cb,_,partition,_,ab,ba,uv,dense⟩ :=
      paper_vertical_axis_local_sides_in_neighborhood s vertical g gi gm
        p (s.position p 2) position Xᶜ closedX.isOpen_compl xp
    refine ⟨U,A,B,g,ou,pu,ca,cb,?_,dense,gD,ab,ba⟩
    rw [← partition]
    ext q
    constructor
    · rintro ⟨u,h⟩
      exact ⟨u,h.2⟩
    · rintro ⟨u,h⟩
      exact ⟨u,uv u,h⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_reflection_invariant_component_union_exhausts
