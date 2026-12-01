import TwoAxisHelicoid.PaperIntegralDisplacement
import TwoAxisHelicoid.PaperIntegralPlaneHomology
import TwoAxisHelicoid.PaperLoopSingularClass

/-! The integral singular homology period map, with target the actual
complex lattice. Its source is mathlib's H₁(T;ℤ), not a renamed loop group. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1200000

variable (L : PeriodPair)

abbrev integralTorusComplex := (torusSingularSet L).chainComplex integralCoefficient
abbrev integralTorusH1 := (integralTorusComplex L).homology 1
abbrev integralLatticeCoefficient := ModuleCat.of ℤ L.lattice

theorem integralTorusH1_eq_functor : integralTorusH1 L=
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj integralCoefficient).obj
      (TopCat.of (PeriodTorus L)) := rfl

def integralDisplacementValue (σ : (torusSingularSet L) _⦋1⦌) : L.lattice :=
  integralSimplexDisplacement L ((TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋1⦌)) σ)

theorem integralDisplacementValue_coboundary (σ : (torusSingularSet L) _⦋2⦌) :
    integralDisplacementValue L ((torusSingularSet L).δ 0 σ)-
      integralDisplacementValue L ((torusSingularSet L).δ 1 σ)+
      integralDisplacementValue L ((torusSingularSet L).δ 2 σ)=0 := by
  let τ := (TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋2⦌)) σ
  have face (i : Fin 3) :
      (TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋1⦌))
        ((torusSingularSet L).δ i σ)=τ.comp (singularSimplexFace i) := rfl
  unfold integralDisplacementValue
  rw [face,face,face]
  exact integralSimplexDisplacement_triangle L τ

def latticeLinearGenerator (v : L.lattice) : integralCoefficient ⟶ integralLatticeCoefficient L :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ L.lattice v)

@[simp] theorem latticeLinearGenerator_apply (v : L.lattice) (n : ℤ) :
    latticeLinearGenerator L v n=n • v := rfl

def integralDisplacementCochain : (integralTorusComplex L).X 1 ⟶ integralLatticeCoefficient L :=
  Sigma.desc (fun σ => latticeLinearGenerator L (integralDisplacementValue L σ))

@[reassoc (attr := simp)] theorem integralDisplacementCochain_ι
    (σ : (torusSingularSet L) _⦋1⦌) :
    (torusSingularSet L).ιChainComplex σ ≫ integralDisplacementCochain L=
      latticeLinearGenerator L (integralDisplacementValue L σ) := by
  simp [integralDisplacementCochain,SSet.ιChainComplex]

theorem integralDisplacementCochain_boundary :
    (integralTorusComplex L).d 2 1 ≫ integralDisplacementCochain L=0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc,SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp,Preadditive.zsmul_comp,integralDisplacementCochain_ι,comp_zero]
  rw [Fin.sum_univ_three]
  norm_num
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  change n • integralDisplacementValue L ((torusSingularSet L).δ 0 σ)-
    n • integralDisplacementValue L ((torusSingularSet L).δ 1 σ)+
    n • integralDisplacementValue L ((torusSingularSet L).δ 2 σ)=0
  rw [← smul_sub,← smul_add,integralDisplacementValue_coboundary,smul_zero]

def integralHomologyDisplacement : integralTorusH1 L ⟶ integralLatticeCoefficient L :=
  (integralTorusComplex L).homologyι 1 ≫
    (integralTorusComplex L).descOpcycles (integralDisplacementCochain L) 2 (by simp)
      (integralDisplacementCochain_boundary L)

theorem integralHomologyDisplacement_cycles :
    (integralTorusComplex L).homologyπ 1 ≫ integralHomologyDisplacement L=
      (integralTorusComplex L).iCycles 1 ≫ integralDisplacementCochain L := by
  unfold integralHomologyDisplacement
  rw [← Category.assoc,HomologicalComplex.homology_π_ι,Category.assoc,HomologicalComplex.p_descOpcycles]

theorem integralLoopSimplex_cycle {x : PeriodTorus L} (γ : Path x x) :
    (torusSingularSet L).ιChainComplex (R:=integralCoefficient) (torusLoopSingularSimplex L γ) ≫
      (integralTorusComplex L).d 1 0=0 := by
  rw [SSet.ιChainComplex_d,Fin.sum_univ_two,torusLoopSingularSimplex_faces]
  simp

def integralLoopHomologyMap {x : PeriodTorus L} (γ : Path x x) :
    integralCoefficient ⟶ integralTorusH1 L :=
  (integralTorusComplex L).liftCycles
    ((torusSingularSet L).ιChainComplex (torusLoopSingularSimplex L γ)) 0 (by simp)
      (integralLoopSimplex_cycle L γ) ≫ (integralTorusComplex L).homologyπ 1

def integralLoopHomologyClass {x : PeriodTorus L} (γ : Path x x) : integralTorusH1 L :=
  integralLoopHomologyMap L γ 1

theorem integralLoopHomologyMap_displacement {x : PeriodTorus L} (γ : Path x x) :
    integralLoopHomologyMap L γ ≫ integralHomologyDisplacement L=
      latticeLinearGenerator L (integralDisplacementValue L (torusLoopSingularSimplex L γ)) := by
  unfold integralLoopHomologyMap
  rw [Category.assoc,integralHomologyDisplacement_cycles,← Category.assoc,
    HomologicalComplex.liftCycles_i,integralDisplacementCochain_ι]

theorem integralLoopHomologyClass_displacement {x : PeriodTorus L} (γ : Path x x) :
    integralHomologyDisplacement L (integralLoopHomologyClass L γ)=
      integralDisplacementValue L (torusLoopSingularSimplex L γ) := by
  have h := congrArg (fun f : integralCoefficient ⟶ integralLatticeCoefficient L => f 1)
    (integralLoopHomologyMap_displacement L γ)
  change integralHomologyDisplacement L (integralLoopHomologyClass L γ)=
    (1:ℤ) • integralDisplacementValue L (torusLoopSingularSimplex L γ) at h
  simpa only [one_smul] using h

theorem integralLoopHomologyClass_displacement_lift (z : ℂ)
    (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1) :
    integralHomologyDisplacement L (integralLoopHomologyClass L γ)=ν := by
  rw [integralLoopHomologyClass_displacement]
  unfold integralDisplacementValue torusLoopSingularSimplex
  rw [Equiv.apply_symm_apply]
  let F := f.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩
  have hF : periodTorusProjection L ∘ F=
      γ.toContinuousMap.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩ := by
    funext s
    exact congrFun hf (StdSimplex.homeomorphI s)
  rw [integralSimplexDisplacement_eq_lift L _ F hF]
  apply Subtype.ext
  change (f (StdSimplex.homeomorphI (.single 1))-
      torusVertexLift L (γ (StdSimplex.homeomorphI (.single 1))))-
    (f (StdSimplex.homeomorphI (.single 0))-
      torusVertexLift L (γ (StdSimplex.homeomorphI (.single 0))))=ν.1
  rw [StdSimplex.homeomorphI_single_one,StdSimplex.homeomorphI_single_zero,
    γ.source,γ.target,h0,h1]
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integralDisplacementCochain_boundary
#print axioms TwoAxisHelicoid.Paper.integralHomologyDisplacement
#print axioms TwoAxisHelicoid.Paper.integralLoopHomologyClass_displacement_lift
