import TwoAxisHelicoid.PaperBasedLoopClasses

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
variable {X : Type} [TopologicalSpace X] (b : X) (p : ∀ y : X, Path b y)

def basedSimplexLoopValue (s : C(StdSimplex ℝ (Fin 2),X)) : basedLoopSubmodule b :=
  ⟨geometricLoopHomologyClass (chosenClosedSimplexLoop b p s),⟨_,rfl⟩⟩

def basedSimplexLoopChainMap :
    (geometricSingularComplex X).X 1 ⟶ ModuleCat.of (ZMod 2) (basedLoopSubmodule b) :=
  Sigma.desc (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
    (basedSimplexLoopValue b p ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ))))

theorem basedSimplexLoopChainMap_simplex (s : C(StdSimplex ℝ (Fin 2),X)) :
    basedSimplexLoopChainMap b p (geometricSimplexChain s) = basedSimplexLoopValue b p s := by
  have h : (geometricSingularSet X).ιChainComplex (geometricSimplex s) ≫ basedSimplexLoopChainMap b p =
      ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ (basedSimplexLoopValue b p s)) := by
    simp only [basedSimplexLoopChainMap,SSet.ιChainComplex,colimit.ι_desc]
    change ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ (basedSimplexLoopValue b p
      (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌))
        ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)).symm s))))) = _
    rw [Equiv.apply_symm_apply]
  have v := congrArg (fun f : spinCoefficient ⟶ ModuleCat.of (ZMod 2) (basedLoopSubmodule b) => f 1) h
  change basedSimplexLoopChainMap b p (geometricSimplexChain s) = (1:ZMod 2) • basedSimplexLoopValue b p s at v
  simpa only [one_smul] using v

private theorem basedLoopDecomposition :
    (geometricSingularComplex X).pOpcycles 1 =
      basedSimplexLoopChainMap b p ≫ ModuleCat.ofHom (basedLoopSubmodule b).subtype ≫
        (geometricSingularComplex X).homologyι 1 +
      (geometricSingularComplex X).d 1 0 ≫ singularVertexPathCorrection b p := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let s := (TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ
  have hs : geometricSimplex s = σ := Equiv.symm_apply_apply _ σ
  change (geometricSingularComplex X).pOpcycles 1
    ((geometricSingularSet X).ιChainComplex (R := spinCoefficient) σ 1) = _
  rw [←hs]
  change singularEdgeClass s = (geometricSingularComplex X).homologyι 1
    ((basedSimplexLoopChainMap b p (geometricSimplexChain s)).1) +
    singularVertexPathCorrection b p ((geometricSingularComplex X).d 1 0 (geometricSimplexChain s))
  rw [basedSimplexLoopChainMap_simplex,geometricSimplexChain_boundary_one,
    map_sub,singularVertexPathCorrection_vertex,singularVertexPathCorrection_vertex]
  exact (sub_add_cancel _ _).symm.trans (congrArg (fun z => z + _)
      (chosenClosedSimplexLoop_edge b p s).symm)

/-- The genuine geometric loop class is onto first singular homology
with F₂ coefficients in every path-connected space, at any base point. -/
theorem geometric_based_loop_surjective [PathConnectedSpace X] (a : geometricSingularH1 X) :
    ∃ γ : Path b b, geometricLoopHomologyClass γ = a := by
  let paths : ∀ y : X, Path b y := fun y => PathConnectedSpace.somePath b y
  let C := geometricSingularComplex X
  have factor : C.homologyπ 1 =
      C.iCycles 1 ≫ basedSimplexLoopChainMap b paths ≫ ModuleCat.ofHom (basedLoopSubmodule b).subtype := by
    apply (cancel_mono (C.homologyι 1)).mp
    rw [HomologicalComplex.homology_π_ι,basedLoopDecomposition b paths]
    simp only [C,Preadditive.comp_add,← Category.assoc,HomologicalComplex.iCycles_d,zero_comp,add_zero]
  obtain ⟨c,hc⟩ := ((ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance) a
  rw [factor] at hc
  exact hc ▸ (basedSimplexLoopChainMap b paths (C.iCycles 1 c)).property

/-- Mod-two characters on a path-connected space are detected by their
values on actual loops, even with the base point fixed in advance. -/
theorem geometric_based_loop_ext [PathConnectedSpace X]
    {A : Type*} (f g : geometricSingularH1 X → A)
    (eq : ∀ γ : Path b b, f (geometricLoopHomologyClass γ) = g (geometricLoopHomologyClass γ)) : f = g := by
  funext a
  obtain ⟨γ,rfl⟩ := geometric_based_loop_surjective b a
  exact eq γ

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.geometric_based_loop_surjective
