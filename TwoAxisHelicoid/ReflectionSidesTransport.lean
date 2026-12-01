import TwoAxisHelicoid.ReflectionChartSides

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Topology Function
open scoped Topology

/-- Local exchanged sides persist under an actual open embedding
intertwining the involutions, including passage to a compactification. -/
theorem reflection_sides_open_embedding {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    (j : M → N) (embedding : IsOpenEmbedding j)
    (f : M → M) (F : N → N) (commute : ∀ q, F (j q)=j (f q))
    (U A B : Set M) (op : IsOpen U) {p : M} (pin : p∈U)
    (connected : IsPreconnected A) (partition : U\{q | f q=q}=A∪B)
    (swap : f '' A=B) :
    j '' U∈𝓝 (j p) ∧ IsPreconnected (j '' A) ∧
      (j '' U)\{q | F q=q}=(j '' A)∪(j '' B) ∧ F '' (j '' A)=j '' B := by
  have imageDifference : j '' (U\{q | f q=q})=(j '' U)\{q | F q=q} := by
    ext q
    constructor
    · rintro ⟨x,⟨xu,off⟩,rfl⟩
      refine ⟨⟨x,xu,rfl⟩,?_⟩
      intro equal
      apply off
      apply embedding.injective
      exact (commute x).symm.trans equal
    · rintro ⟨⟨x,xu,rfl⟩,off⟩
      refine ⟨x,⟨xu,?_⟩,rfl⟩
      intro equal
      exact off ((commute x).trans (congrArg j equal))
  refine ⟨(embedding.isOpenMap _ op).mem_nhds (mem_image_of_mem j pin),
    connected.image j embedding.continuous.continuousOn,?_,?_⟩
  · rw [← imageDifference,partition,image_union]
  · rw [image_image,show (fun x => F (j x))=(fun x => j (f x)) from funext commute,
      ← image_image,swap]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.reflection_sides_open_embedding
