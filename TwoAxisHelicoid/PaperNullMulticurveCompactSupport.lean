import TwoAxisHelicoid.PaperCompactSingularChainSupport

/-! A finite family of closed curves null in singular H1 has an actual
compact homological support. It remains null already in every subspace
containing this compact set, even if that subspace has many ends. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial BigOperators
variable {X Y J : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype J]

def spinLoopSimplex (u : C(OrientationCircle,X)) : spinSimplex X 1 :=
  (geometricOrientationCircleLoop u).toContinuousMap.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩

theorem spin_null_iff_singular_filling (u : J→C(OrientationCircle,X)) :
    (∑ i,geometricCircleHomologyClass (u i))=0 ↔
      ∃ b : (geometricSingularComplex X).X 2,(geometricSingularComplex X).d 2 1 b=∑ i,geometricSimplexChain (spinLoopSimplex (u i)) := by
  let C := geometricSingularComplex X
  let z := ∑ i,geometricSimplexChain (spinLoopSimplex (u i))
  have cmp : C.homologyι 1 (∑ i,geometricCircleHomologyClass (u i))=C.pOpcycles 1 z := by
    dsimp only [z]
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl (fun i _=>geometricLoopHomologyClass_opcycles (geometricOrientationCircleLoop (u i)))
  have eq : (∑ i,geometricCircleHomologyClass (u i))=0 ↔ C.pOpcycles 1 z=0 := by
    rw [←cmp]
    constructor
    · intro h;rw [h,map_zero]
    · intro h;exact ((ModuleCat.mono_iff_injective (C.homologyι 1)).mp inferInstance) (h.trans (map_zero (C.homologyι 1).hom).symm)
  rw [eq]
  have fact := (C.sc 1).moduleCat_pOpcycles_eq_zero_iff z
  change C.pOpcycles 1 z=0 ↔ ∃ b : C.X ((ComplexShape.down ℕ).prev 1),C.d _ 1 b=z at fact
  have index : (ComplexShape.down ℕ).prev 1=2 := (ComplexShape.down ℕ).prev_eq' (by decide)
  rw [index] at fact
  exact fact

theorem spin_chain_expands_in_finite_family {n : ℕ} (b : (geometricSingularComplex X).X n) :
    ∃ (I : Type) (_ : Fintype I) (s : I→spinSimplex X n) (c : I→ZMod 2),(∑ i,c i • geometricSimplexChain (s i))=b := by
  classical
  obtain ⟨w,eq⟩ := spin_singular_simplex_expansion b
  refine ⟨w.support,inferInstance,fun i=>i.1,fun i=>w i.1,?_⟩
  rw [←eq]
  exact Finset.sum_attach w.support (fun i=>w i • geometricSimplexChain i)

theorem finite_null_circle_family_has_compact_homological_support (u : J→C(OrientationCircle,X))
    (null : (∑ i,geometricCircleHomologyClass (u i))=0) :
    ∃ K : Set X,IsCompact K ∧ (∀ j,range (u j)⊆K) ∧ ∀ U : Set X,K⊆U →
      ∃ v : J→C(OrientationCircle,U),(∀ j t,(v j t:X)=u j t) ∧ (∑ j,geometricCircleHomologyClass (v j))=0 := by
  classical
  obtain ⟨b,hb⟩ := (spin_null_iff_singular_filling u).mp null
  obtain ⟨I,inst,S,c,fill⟩ := spin_chain_expands_in_finite_family b
  let K := (⋃ j,range (u j)) ∪ ⋃ i,range (S i)
  have core (j : J) : range (u j) ⊆ K := (subset_iUnion (fun k=>range (u k)) j).trans subset_union_left
  have tris (i : I) : range (S i) ⊆ K := (subset_iUnion (fun k=>range (S k)) i).trans subset_union_right
  refine ⟨K,(isCompact_iUnion (fun j=>isCompact_range (u j).continuous)).union
    (isCompact_iUnion (fun i=>isCompact_range (S i).continuous)),core,fun U hU=>?_⟩
  let v : J→C(OrientationCircle,U) := fun j=>⟨fun p=>⟨u j p,hU (core j (mem_range_self p))⟩,(u j).continuous.subtype_mk _⟩
  let σ : I→spinSimplex U 2 := fun i=>⟨fun p=>⟨S i p,hU (tris i (mem_range_self p))⟩,(S i).continuous.subtype_mk _⟩
  let inc : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let W := ∑ i,c i • geometricSimplexChain (σ i)
  have maps : (geometricSingularMap inc).f 2 W=b := by
    change (geometricSingularMap inc).f 2 (∑ i,c i • geometricSimplexChain (σ i))=b
    rw [map_sum,←fill]
    refine Finset.sum_congr rfl (fun i _=>?_)
    rw [map_smul,geometricSimplexChain_map]
    rfl
  refine ⟨v,fun _ _=>rfl,(spin_null_iff_singular_filling v).mpr ⟨W,?_⟩⟩
  apply geometric_singular_chain_map_injective inc Subtype.val_injective 1
  have com := ConcreteCategory.congr_hom ((geometricSingularMap inc).comm 2 1) W
  change (geometricSingularComplex X).d 2 1 ((geometricSingularMap inc).f 2 W)=
    (geometricSingularMap inc).f 1 ((geometricSingularComplex U).d 2 1 W) at com
  rw [←com,maps,hb,map_sum]
  exact Finset.sum_congr rfl (fun j _=>((geometricSimplexChain_map inc (spinLoopSimplex (v j))).symm))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_null_circle_family_has_compact_homological_support
