import TwoAxisHelicoid.PaperSpinClopenComponent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Classical Set Topology TopologicalSpace CategoryTheory Convexity
open scoped Topology Simplicial BigOperators

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem spin_homology_finite_edge_expansion (x : geometricSingularH1 X) :
    ∃ (J : Type) (_ : Fintype J) (σ : J→spinSimplex X 1) (a : J→ZMod 2),
      (geometricSingularComplex X).homologyι 1 x=∑ j,a j • singularEdgeClass (σ j) := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((geometricSingularComplex X).homologyπ 1)).mp inferInstance x
  let K := geometricSingularComplex X
  obtain ⟨J,inst,σ,a,decomp⟩ := spin_chain_expands_in_finite_family (K.iCycles 1 z)
  refine ⟨J,inst,σ,a,?_⟩
  have h := ConcreteCategory.congr_hom (K.homology_π_ι 1) z
  change (K.homologyι 1) (K.homologyπ 1 z)= K.pOpcycles 1 (K.iCycles 1 z) at h
  rw [h,←decomp,map_sum]
  exact Finset.sum_congr rfl (fun j _=>map_smul (K.pOpcycles 1).hom _ _)

theorem spin_homology_map_edge_expansion (f : C(X,Y)) {x : geometricSingularH1 X}
    {J : Type} [Fintype J] (σ : J→spinSimplex X 1) (a : J→ZMod 2)
    (eq : (geometricSingularComplex X).homologyι 1 x=∑ j,a j • singularEdgeClass (σ j)) :
    (geometricSingularComplex Y).homologyι 1 (geometricSingularH1Map f x)=
      ∑ j,a j • singularEdgeClass (f.comp (σ j)) := by
  let g := geometricSingularMap f
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyι_naturality g 1) x
  change (geometricSingularComplex Y).homologyι 1 (geometricSingularH1Map f x)=
    HomologicalComplex.opcyclesMap g 1 ((geometricSingularComplex X).homologyι 1 x) at h
  rw [h,eq,map_sum]
  refine Finset.sum_congr rfl (fun j _=>?_ )
  rw [map_smul]
  apply congrArg (a j • ·)
  have p := ConcreteCategory.congr_hom (HomologicalComplex.p_opcyclesMap g 1) (geometricSimplexChain (σ j))
  change HomologicalComplex.opcyclesMap g 1 (singularEdgeClass (σ j))=
    (geometricSingularComplex Y).pOpcycles 1 (g.f 1 (geometricSimplexChain (σ j))) at p
  rw [p,geometricSimplexChain_map]
  rfl

/-- Every mod-two H1 class is a sum of classes from a finite set of its space's
open connected components. In particular this applies to the empty space and
to open subsets with infinitely many components. -/
theorem spin_singularH1_finite_component_sum [LocallyConnectedSpace X] (x : geometricSingularH1 X) :
    ∃ T : Finset (SpinOpenComponent X),
      ∑ V∈T,geometricSingularH1Map (openSubsetContinuousInclusion V.1)
        (geometricSingularH1Map (spinComponentRetract V) x)=x := by
  classical
  obtain ⟨J,inst,σ,a,decomp⟩ := spin_homology_finite_edge_expansion x
  let v (j : J) := spinComponentAt (σ j (.single 0))
  let T := Finset.univ.image v
  refine ⟨T,?_⟩
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex X).homologyι 1)).mp inferInstance
  rw [map_sum,decomp]
  have each (V : SpinOpenComponent X) :
      (geometricSingularComplex X).homologyι 1 (geometricSingularH1Map (openSubsetContinuousInclusion V.1)
        (geometricSingularH1Map (spinComponentRetract V) x)) =
        ∑ j,a j • (if V=v j then singularEdgeClass (σ j) else 0) := by
    have h := spin_homology_map_edge_expansion (spinComponentRetract V) σ a decomp
    rw [spin_homology_map_edge_expansion (openSubsetContinuousInclusion V.1) _ a h]
    exact Finset.sum_congr rfl (fun j _=>congrArg (a j • ·) (spinComponentEdge V (σ j)))
  simp only [each]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _=>?_ )
  rw [Finset.sum_eq_single (v j)]
  · simp
  · intro i _ ne
    simp [ne]
  · intro no
    exact (no (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)).elim

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_singularH1_finite_component_sum
