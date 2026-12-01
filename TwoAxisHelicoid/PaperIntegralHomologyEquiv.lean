import TwoAxisHelicoid.PaperIntegralLatticeHomology

/-! The genuine integral singular homology calculation H₁(C/Λ;Z) ≃ Λ.
An actual edge decomposition and cancellation of vertices on cycles prove
surjectivity and injectivity; no Hurewicz theorem is assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1800000

variable (L : PeriodPair)

def integralVertexCorrectionMap : (integralTorusComplex L).X 0 ⟶
    (integralTorusComplex L).opcycles 1 :=
  Sigma.desc (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _
    (integralTorusVertexEdge L
      (((TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋0⦌)) σ) (.single 0)))))

theorem integralVertexCorrectionMap_vertex (x : PeriodTorus L) :
    integralVertexCorrectionMap L (integralVertexChain x)=integralTorusVertexEdge L x := by
  have h : (torusSingularSet L).ιChainComplex (geometricSimplex (ContinuousMap.const _ x)) ≫
      integralVertexCorrectionMap L=ModuleCat.ofHom
        (LinearMap.toSpanSingleton ℤ _ (integralTorusVertexEdge L x)) := by
    simp only [integralVertexCorrectionMap,SSet.ιChainComplex,colimit.ι_desc]
    change ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _
      (integralTorusVertexEdge L
        (((TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋0⦌))
          (geometricSimplex (ContinuousMap.const _ x))) (.single 0))))=_
    simp [geometricSimplex]
  have he := congrArg (fun f : integralCoefficient ⟶ (integralTorusComplex L).opcycles 1 => f 1) h
  change integralVertexCorrectionMap L (integralVertexChain x)=
    (LinearMap.toSpanSingleton ℤ _ (integralTorusVertexEdge L x)) (1 : ℤ) at he
  rw [LinearMap.toSpanSingleton_apply] at he
  exact he.trans ((int_smul_eq_zsmul ((integralGeometricComplex (PeriodTorus L)).opcycles 1).isModule
    1 (integralTorusVertexEdge L x)).trans (one_zsmul _))

theorem integralSingular_edge_reconstruction :
    (integralTorusComplex L).pOpcycles 1=
      integralDisplacementCochain L ≫ integralLatticeHomologyMap L ≫
        (integralTorusComplex L).homologyι 1+
      (integralTorusComplex L).d 1 0 ≫ integralVertexCorrectionMap L := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let τ := (TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋1⦌)) σ
  have hτ : geometricSimplex τ=σ := Equiv.symm_apply_apply _ σ
  have hdisp : integralDisplacementCochain L (integralSimplexChain τ)=
      integralSimplexDisplacement L τ := by
    have h := congrArg (fun f : integralCoefficient ⟶ integralLatticeCoefficient L => f 1)
      (integralDisplacementCochain_ι L σ)
    change integralDisplacementCochain L
      ((torusSingularSet L).ιChainComplex (R:=integralCoefficient) σ 1)=
        (1:ℤ) • integralDisplacementValue L σ at h
    simpa only [one_smul,integralSimplexChain,hτ,integralDisplacementValue,τ] using h
  change (integralTorusComplex L).pOpcycles 1
      ((torusSingularSet L).ιChainComplex (R:=integralCoefficient) σ 1)=_
  rw [← hτ]
  change integralEdgeClass τ=(integralTorusComplex L).homologyι 1
      (integralLatticeHomologyMap L (integralDisplacementCochain L (integralSimplexChain τ)))+
    integralVertexCorrectionMap L ((integralTorusComplex L).d 1 0 (integralSimplexChain τ))
  rw [hdisp,integralLatticeHomologyMap_opcycles,integralSimplexChain_boundary_one,map_sub,
    integralVertexCorrectionMap_vertex,integralVertexCorrectionMap_vertex,integralEdgeClass_decomposition]
  abel

theorem integralHomologyReconstruction_eq_id :
    integralHomologyDisplacement L ≫ integralLatticeHomologyMap L=𝟙 _ := by
  apply (cancel_epi ((integralTorusComplex L).homologyπ 1)).mp
  apply (cancel_mono ((integralTorusComplex L).homologyι 1)).mp
  rw [Category.comp_id]
  simp only [← Category.assoc,integralHomologyDisplacement_cycles]
  have h := congrArg (fun f => (integralTorusComplex L).iCycles 1 ≫ f)
    (integralSingular_edge_reconstruction L)
  simp only [Preadditive.comp_add,← Category.assoc,
    HomologicalComplex.iCycles_d,zero_comp] at h
  rw [add_zero] at h
  rw [HomologicalComplex.homology_π_ι]
  exact h.symm

theorem integralLatticeHomologyMap_leftInverse :
    Function.LeftInverse (integralLatticeHomologyMap L) (integralHomologyDisplacement L) := by
  intro x
  exact congrArg (fun f : integralTorusH1 L ⟶ integralTorusH1 L => f x)
    (integralHomologyReconstruction_eq_id L)

/-- Its source is exactly `singularHomologyFunctor (ModuleCat ℤ) 1` applied
to the constant coefficient module ℤ and the actual quotient torus. -/
def integralTorusHomologyEquiv : integralTorusH1 L ≃ₗ[ℤ] L.lattice :=
  LinearEquiv.ofLinearMap (integralHomologyDisplacement L).hom (integralLatticeHomologyMap L).hom
    (by apply LinearMap.ext; intro v; exact integralLatticeHomologyMap_displacement L v)
    (by apply LinearMap.ext; intro x; exact integralLatticeHomologyMap_leftInverse L x)

theorem integralTorusHomologyEquiv_loop_lift (z : ℂ)
    (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1) :
    integralTorusHomologyEquiv L (integralLoopHomologyClass L γ)=ν :=
  integralLoopHomologyClass_displacement_lift L z γ f hf h0 ν h1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integralSingular_edge_reconstruction
#print axioms TwoAxisHelicoid.Paper.integralHomologyReconstruction_eq_id
#print axioms TwoAxisHelicoid.Paper.integralTorusHomologyEquiv
