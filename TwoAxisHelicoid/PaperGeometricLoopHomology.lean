import TwoAxisHelicoid.PaperSingularPathComparison
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! Actual singular-H₁ loop classes and their functoriality on arbitrary
spaces. No torus marking or chosen representative is part of this definition. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Topology Simplicial
set_option maxHeartbeats 1400000

abbrev geometricSingularH1 (X : Type) [TopologicalSpace X] :=
  (geometricSingularComplex X).homology 1

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def geometricLoopSingularSimplex {x : X} (γ : Path x x) :
    (geometricSingularSet X) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of (X)) (.op ⦋1⦌)).symm
    (γ.toContinuousMap.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩)

theorem geometricLoopSingularSimplex_faces {x : X} (γ : Path x x) :
    (geometricSingularSet X).δ 0 (geometricLoopSingularSimplex γ)=
      (geometricSingularSet X).δ 1 (geometricLoopSingularSimplex γ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (X)) (.op ⦋0⦌)).injective
  have hf (i : Fin 2) :
      (TopCat.toSSetObjEquiv (TopCat.of (X)) (.op ⦋0⦌))
        ((geometricSingularSet X).δ i (geometricLoopSingularSimplex γ))=
        ((TopCat.toSSetObjEquiv (TopCat.of (X)) (.op ⦋1⦌))
          (geometricLoopSingularSimplex γ)).comp (singularSimplexFace i) := rfl
  rw [hf,hf]
  ext t
  have ht : t=StdSimplex.single 0 := by
    apply StdSimplex.ext
    ext j
    have hj : j=0 := Fin.eq_zero j
    subst j
    simp
  subst t
  simp [geometricLoopSingularSimplex,singularSimplexFace,StdSimplex.map_single,Fin.succAbove]

theorem geometricLoopSingularSimplex_cycle {x : X} (γ : Path x x) :
    (geometricSingularSet X).ιChainComplex (R:=spinCoefficient) (geometricLoopSingularSimplex γ) ≫
      (geometricSingularComplex X).d 1 0=0 := by
  rw [SSet.ιChainComplex_d,Fin.sum_univ_two,geometricLoopSingularSimplex_faces]
  simp

def geometricLoopHomologyMap {x : X} (γ : Path x x) :
    spinCoefficient ⟶ geometricSingularH1 X :=
  (geometricSingularComplex X).liftCycles
    ((geometricSingularSet X).ιChainComplex (geometricLoopSingularSimplex γ)) 0 (by simp)
      (geometricLoopSingularSimplex_cycle γ) ≫ (geometricSingularComplex X).homologyπ 1

def geometricLoopHomologyClass {x : X} (γ : Path x x) : geometricSingularH1 X :=
  geometricLoopHomologyMap γ 1

theorem geometricLoopHomologyClass_opcycles {x : X} (γ : Path x x) :
    (geometricSingularComplex X).homologyι 1 (geometricLoopHomologyClass γ)=
      singularEdgeClass (γ.toContinuousMap.comp
        ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩) := by
  have h : geometricLoopHomologyMap γ ≫ (geometricSingularComplex X).homologyι 1=
      (geometricSingularSet X).ιChainComplex (geometricLoopSingularSimplex γ) ≫
        (geometricSingularComplex X).pOpcycles 1 := by
    unfold geometricLoopHomologyMap
    rw [Category.assoc,HomologicalComplex.homology_π_ι,← Category.assoc,HomologicalComplex.liftCycles_i]
  exact congrArg (fun f : spinCoefficient ⟶ (geometricSingularComplex X).opcycles 1 => f 1) h

def geometricSingularH1Map (f : C(X,Y)) : geometricSingularH1 X ⟶ geometricSingularH1 Y :=
  HomologicalComplex.homologyMap (geometricSingularMap f) 1

theorem geometricSingularH1Map_eq_functor (f : C(X,Y)) : geometricSingularH1Map f=
    ((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).map
      (TopCat.ofHom f) := rfl

theorem geometricLoopHomologyClass_map (f : C(X,Y)) {x : X} (γ : Path x x) :
    geometricSingularH1Map f (geometricLoopHomologyClass γ)=
      geometricLoopHomologyClass (γ.map f.continuous) := by
  apply (ModuleCat.mono_iff_injective ((geometricSingularComplex Y).homologyι 1)).mp inferInstance
  have hn := congrArg (fun g : geometricSingularH1 X ⟶ (geometricSingularComplex Y).opcycles 1 =>
      g (geometricLoopHomologyClass γ))
    (HomologicalComplex.homologyι_naturality (geometricSingularMap f) 1)
  change (geometricSingularComplex Y).homologyι 1
      (geometricSingularH1Map f (geometricLoopHomologyClass γ))=
    HomologicalComplex.opcyclesMap (geometricSingularMap f) 1
      ((geometricSingularComplex X).homologyι 1 (geometricLoopHomologyClass γ)) at hn
  rw [hn,geometricLoopHomologyClass_opcycles,geometricLoopHomologyClass_opcycles]
  let σ := γ.toContinuousMap.comp
    ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩
  have hp := congrArg (fun g : (geometricSingularComplex X).X 1 ⟶
      (geometricSingularComplex Y).opcycles 1 => g (geometricSimplexChain σ))
    (HomologicalComplex.p_opcyclesMap (geometricSingularMap f) 1)
  change HomologicalComplex.opcyclesMap (geometricSingularMap f) 1
      (singularEdgeClass σ)=
    (geometricSingularComplex Y).pOpcycles 1
      ((geometricSingularMap f).f 1 (geometricSimplexChain σ)) at hp
  rw [geometricSimplexChain_map] at hp
  exact hp

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.geometricLoopHomologyClass_map
