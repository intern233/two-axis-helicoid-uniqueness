import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Data.Real.Basic

namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology

/-- The local complement of two arms has two connected sides, each
containing a point where the indicated scalar is positive. The sets
are required in every prescribed neighborhood. -/
def TwoPositiveSidesAt {E : Type*} [TopologicalSpace E] (f : E → ℝ)
    (arms : Set E) (z : E) : Prop :=
  ∀ W∈𝓝 z, ∃ U∈𝓝 z, ∃ A B : Set E,
    U\arms⊆A∪B ∧ (A∪B)⊆W\arms ∧ IsPreconnected A ∧ IsPreconnected B ∧
      (∃ a∈A, 0<f a) ∧ (∃ b∈B, 0<f b)

/-- The local two-side condition is invariant under a genuine local
coordinate change. A global extension of the coordinate map is not
assumed. -/
theorem TwoPositiveSidesAt.map_chart {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F]
    (e : OpenPartialHomeomorph E F) {f : F → ℝ} {arms : Set E} {z : E}
    (center : z∈e.source) (contained : arms⊆e.source)
    (sides : TwoPositiveSidesAt (f ∘ e) arms z) :
    TwoPositiveSidesAt f (e '' arms) (e z) := by
  intro W wn
  have vn : e.source∩e ⁻¹' W∈𝓝 z :=
    inter_mem (e.open_source.mem_nhds center) ((e.continuousAt center).eventually wn)
  obtain ⟨U,un,A,B,cover,inside,ca,cb,⟨a,aA,ap⟩,⟨b,bB,bp⟩⟩ :=
    sides (e.source∩e ⁻¹' W) vn
  have sourceA : A⊆e.source := fun q hq => (inside (Or.inl hq)).1.1
  have sourceB : B⊆e.source := fun q hq => (inside (Or.inr hq)).1.1
  refine ⟨e '' (U∩e.source),e.image_mem_nhds center
    (inter_mem un (e.open_source.mem_nhds center)),e '' A,e '' B,?_,?_,
    ca.image e (e.continuousOn.mono sourceA),cb.image e (e.continuousOn.mono sourceB),
    ⟨e a,mem_image_of_mem e aA,ap⟩,⟨e b,mem_image_of_mem e bB,bp⟩⟩
  · rintro q ⟨⟨u,⟨uU,us⟩,rfl⟩,off⟩
    have notArm : u∉arms := fun member => off (mem_image_of_mem e member)
    rcases cover ⟨uU,notArm⟩ with ua | ub
    · exact Or.inl (mem_image_of_mem e ua)
    · exact Or.inr (mem_image_of_mem e ub)
  · intro q member
    have representative : ∃ u∈A∪B, e u=q := by
      rcases member with ⟨u,ua,equal⟩ | ⟨u,ub,equal⟩
      · exact ⟨u,Or.inl ua,equal⟩
      · exact ⟨u,Or.inr ub,equal⟩
    obtain ⟨u,hu,rfl⟩ := representative
    have point := inside hu
    refine ⟨point.1.2,?_⟩
    rintro ⟨v,hv,equal⟩
    have same : v=u := e.injOn (contained hv) point.1.1 equal
    exact point.2 (same ▸ hv)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.TwoPositiveSidesAt.map_chart
