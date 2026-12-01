import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas

/-! A reflection-invariant union of open complementary components
propagates across each genuine two-sided mirror. The exceptional crossing
point is removed before applying connectedness. -/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Topology Function

theorem reflection_invariant_component_union_exhausts {M : Type*} [TopologicalSpace M]
    (W S D : Set M) (connected : IsConnected W) (insideW : S⊆W)
    (nonempty : D.Nonempty) (insideS : D⊆S) (openD : IsOpen D)
    (relClosed : closure D∩S⊆D)
    (localSides : ∀ p∈W, p∉S → ∃ (U A B : Set M) (f : M ≃ₜ M),
      IsOpen U ∧ p∈U ∧ IsConnected A ∧ IsConnected B ∧
      U∩S=A∪B ∧ U⊆closure (A∪B) ∧
      f '' D=D ∧ f '' A=B ∧ f '' B=A) : S⊆D := by
  have connectedSubset {C : Set M} (conn : IsConnected C) (cs : C⊆S)
      (meet : (C∩D).Nonempty) : C⊆D := by
    have cover : C⊆D∪(closure D)ᶜ := by
      intro p hp
      by_cases hd : p∈closure D
      · exact Or.inl (relClosed ⟨hd,cs hp⟩)
      · exact Or.inr hd
    rcases conn.isPreconnected.subset_or_subset openD isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) cover with all|none
    · exact all
    · obtain ⟨p,hp,hd⟩ := meet
      exact (none hp (subset_closure hd)).elim
  have locally (p : M) (wp : p∈W) (dp : p∈closure D) :
      ∃ U : Set M, IsOpen U ∧ p∈U ∧ U⊆closure D := by
    by_cases sp : p∈S
    · exact ⟨D,openD,relClosed ⟨dp,sp⟩,subset_closure⟩
    obtain ⟨U,A,B,f,ou,pu,ca,cb,partition,dense,preserve,ab,ba⟩ := localSides p wp sp
    obtain ⟨x,xu,xd⟩ := (mem_closure_iff.mp dp) U ou pu
    have xa : x∈A∪B := partition ▸ ⟨xu,insideS xd⟩
    have asub : A⊆S := fun q hq => (show q∈U∩S from partition ▸ Or.inl hq).2
    have bsub : B⊆S := fun q hq => (show q∈U∩S from partition ▸ Or.inr hq).2
    have both : A⊆D ∧ B⊆D := by
      rcases xa with xa|xb
      · have ad : A⊆D := connectedSubset ca asub ⟨x,xa,xd⟩
        refine ⟨ad,?_⟩
        intro q hq
        rw [← ab] at hq
        obtain ⟨y,hy,rfl⟩ := hq
        exact preserve ▸ mem_image_of_mem f (ad hy)
      · have bd : B⊆D := connectedSubset cb bsub ⟨x,xb,xd⟩
        refine ⟨?_,bd⟩
        intro q hq
        rw [← ba] at hq
        obtain ⟨y,hy,rfl⟩ := hq
        exact preserve ▸ mem_image_of_mem f (bd hy)
    exact ⟨U,ou,pu,dense.trans (closure_mono (union_subset both.1 both.2))⟩
  let : ConnectedSpace W := isConnected_iff_connectedSpace.mp connected
  have op : IsOpen ((Subtype.val : W → M) ⁻¹' closure D) := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨U,ou,pu,inside⟩ := locally p p.2 hp
    exact Filter.mem_of_superset ((ou.preimage continuous_subtype_val).mem_nhds pu)
      (fun q hq => inside hq)
  have cl : IsClosed ((Subtype.val : W → M) ⁻¹' closure D) :=
    isClosed_closure.preimage continuous_subtype_val
  have ne : ((Subtype.val : W → M) ⁻¹' closure D).Nonempty := by
    obtain ⟨p,hp⟩ := nonempty
    exact ⟨⟨p,insideW (insideS hp)⟩,subset_closure hp⟩
  have all := (show IsClopen ((Subtype.val : W → M) ⁻¹' closure D) from ⟨cl,op⟩).eq_univ ne
  intro p hp
  apply relClosed
  refine ⟨?_,hp⟩
  have h : (⟨p,insideW hp⟩ : W)∈(Subtype.val : W → M) ⁻¹' closure D := by
    rw [all]
    exact mem_univ _
  exact h

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.reflection_invariant_component_union_exhausts
