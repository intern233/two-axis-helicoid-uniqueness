import TwoAxisHelicoid.PaperSimplyConnectedSingularEdges
import TwoAxisHelicoid.PaperSingularChainGeometry

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
variable {X : Type} [TopologicalSpace X] (b : X) (p : ∀ y : X, Path b y)

/-- A chosen path from the base point gives a linear correction for every vertex. -/
def singularVertexPathCorrection : (geometricSingularComplex X).X 0 ⟶
    (geometricSingularComplex X).opcycles 1 :=
  Sigma.desc (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
    (intervalSingularEdge (p (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋0⦌)) σ)
      (.single 0))).toContinuousMap)))

theorem singularVertexPathCorrection_vertex (x : X) :
    singularVertexPathCorrection b p (singularVertexChain x)=intervalSingularEdge (p x).toContinuousMap := by
  have h : (geometricSingularSet X).ιChainComplex (geometricSimplex (ContinuousMap.const _ x)) ≫
      singularVertexPathCorrection b p=ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
        (intervalSingularEdge (p x).toContinuousMap)) := by
    simp only [singularVertexPathCorrection,SSet.ιChainComplex,colimit.ι_desc]
    change ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
      (intervalSingularEdge (p (((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋0⦌))
        (geometricSimplex (ContinuousMap.const _ x))) (.single 0))).toContinuousMap))=_
    apply congrArg (fun y:X=> ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
      (intervalSingularEdge (p y).toContinuousMap)))
    change ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋0⦌)) ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋0⦌)).symm (ContinuousMap.const _ x))) (.single 0)=x
    rw [Equiv.apply_symm_apply]
    rfl
  have he:=congrArg (fun f : spinCoefficient ⟶ (geometricSingularComplex X).opcycles 1 => f 1) h
  change singularVertexPathCorrection b p (singularVertexChain x)=
    (1 : ZMod 2) • intervalSingularEdge (p x).toContinuousMap at he
  simpa only [one_smul] using he

theorem simply_connected_singular_boundary_factorization [SimplyConnectedSpace X] :
    (geometricSingularComplex X).pOpcycles 1=
      (geometricSingularComplex X).d 1 0 ≫ singularVertexPathCorrection b p := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let τ:=(TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋1⦌)) σ
  have ht : geometricSimplex τ=σ := Equiv.symm_apply_apply _ σ
  change (geometricSingularComplex X).pOpcycles 1
      ((geometricSingularSet X).ιChainComplex (R:=spinCoefficient) σ 1)=_
  rw [←ht]
  change singularEdgeClass τ=singularVertexPathCorrection b p
    ((geometricSingularComplex X).d 1 0 (geometricSimplexChain τ))
  rw [geometricSimplexChain_boundary_one,map_sub,singularVertexPathCorrection_vertex,
    singularVertexPathCorrection_vertex]
  exact simply_connected_singular_edge_difference b p τ

/-- Every true mod-two singular one-cycle in a simply connected space
vanishes in homology. The proof factors the quotient by triangle
boundaries through the actual boundary map on edges. -/
theorem simply_connected_geometric_h1_zero [SimplyConnectedSpace X] (a : geometricSingularH1 X) : a=0 := by
  let b:X:=Classical.choice (inferInstance : Nonempty X)
  let p:∀y:X,Path b y:=fun y=> (PathConnectedSpace.joined b y).some
  have idzero : (𝟙 (geometricSingularH1 X))=0 := by
    apply (cancel_epi ((geometricSingularComplex X).homologyπ 1)).mp
    apply (cancel_mono ((geometricSingularComplex X).homologyι 1)).mp
    rw [Category.comp_id,HomologicalComplex.homology_π_ι,
      simply_connected_singular_boundary_factorization b p,←Category.assoc,
      HomologicalComplex.iCycles_d,zero_comp,comp_zero,zero_comp]
  exact congrArg (fun f : geometricSingularH1 X ⟶ geometricSingularH1 X => f a) idzero

theorem simply_connected_geometric_h1_subsingleton [SimplyConnectedSpace X] :
    Subsingleton (geometricSingularH1 X) :=
  ⟨fun a b => (simply_connected_geometric_h1_zero a).trans (simply_connected_geometric_h1_zero b).symm⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.simply_connected_geometric_h1_subsingleton
