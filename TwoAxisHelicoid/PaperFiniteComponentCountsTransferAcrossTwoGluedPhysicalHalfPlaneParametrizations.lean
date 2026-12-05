import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Set.Finite.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

/-- Finitely many constituent domains retain a finite component count
under two continuous material parametrizations, including when their
images overlap. -/
theorem finitely_many_components_in_two_material_parameters_bound_the_components_of_their_union
    {X Z:Type*}[TopologicalSpace X][TopologicalSpace Z]
    (f:X→Z)(g:X→Z)(U:Set X)(V:Set X)(cf:ContinuousOn f U)(cg:ContinuousOn g V)
    (uf:(connectedComponentIn U '' U).Finite)(vf:(connectedComponentIn V '' V).Finite):
    let W:=f '' U ∪ g '' V
    (connectedComponentIn W '' W).Finite:=by
  classical
  intro W
  have one (j:X→Z)(D:Set X)(cj:ContinuousOn j D)
      (fin:(connectedComponentIn D '' D).Finite)(inside:j '' D⊆W):
      ((connectedComponentIn W ∘ j) '' D).Finite:=by
    let rep:Set X→Set (Set Z):=fun C=>if h:C.Nonempty then {connectedComponentIn W (j h.choose)} else ∅
    have small(C:Set X):(rep C).Finite:=by dsimp [rep];split <;> simp
    apply (fin.biUnion (fun C _=>small C)).subset
    rintro _ ⟨y,hy,rfl⟩
    let C:=connectedComponentIn D y
    have non:C.Nonempty:=⟨y,mem_connectedComponentIn hy⟩
    have belongs:j non.choose∈connectedComponentIn W (j y):=
      connectedComponentIn_mono _ inside (cj.mapsTo_connectedComponentIn hy non.choose_spec)
    apply mem_iUnion.mpr
    refine ⟨C,mem_iUnion.mpr ⟨mem_image_of_mem _ hy,?_⟩⟩
    simp only [rep,dite_eq_left non,mem_singleton_iff,comp_apply]
    exact connectedComponentIn_eq belongs
  have e:connectedComponentIn W '' W=(connectedComponentIn W ∘ f) '' U ∪ (connectedComponentIn W ∘ g) '' V:=by
    simp only [W,image_union,image_image]
    rfl
  rw [e]
  have leftB:f '' U⊆W:=subset_union_left
  have rightB:g '' V⊆W:=subset_union_right
  exact (one f U cf uf leftB).union (one g V cg vf rightB)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finitely_many_components_in_two_material_parameters_bound_the_components_of_their_union
