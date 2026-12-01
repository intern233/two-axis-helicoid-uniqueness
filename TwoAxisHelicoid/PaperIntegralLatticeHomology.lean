import TwoAxisHelicoid.PaperIntegralStraightEdges
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! Lattice elements define genuine integral singular-homology classes.
Additivity is proved in the actual two-boundary quotient. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1400000

variable (L : PeriodPair)

def integralStraightLoop (ν : L.lattice) :
    Path (periodTorusProjection L 0) (periodTorusProjection L 0) where
  toFun s := periodTorusProjection L ((s.1 : ℝ) • ν.1)
  continuous_toFun := QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by
    change periodTorusProjection L ((1 : ℝ) • ν.1)=periodTorusProjection L 0
    simpa using periodTorusProjection_add_lattice L 0 ν.1 ν.2

theorem integralLoopHomologyClass_opcycles {x : PeriodTorus L} (γ : Path x x) :
    (integralTorusComplex L).homologyι 1 (integralLoopHomologyClass L γ)=
      integralEdgeClass (γ.toContinuousMap.comp
        ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩) := by
  have h : integralLoopHomologyMap L γ ≫ (integralTorusComplex L).homologyι 1=
      (torusSingularSet L).ιChainComplex (torusLoopSingularSimplex L γ) ≫
        (integralTorusComplex L).pOpcycles 1 := by
    unfold integralLoopHomologyMap
    rw [Category.assoc,HomologicalComplex.homology_π_ι,← Category.assoc,HomologicalComplex.liftCycles_i]
  exact congrArg (fun f : integralCoefficient ⟶ (integralTorusComplex L).opcycles 1 => f 1) h

def integralLatticeHomology (ν : L.lattice) : integralTorusH1 L :=
  integralLoopHomologyClass L (integralStraightLoop L ν)

theorem integralLatticeHomology_opcycles (ν : L.lattice) :
    (integralTorusComplex L).homologyι 1 (integralLatticeHomology L ν)=
      integralTorusLatticeEdge L ν := by
  rw [integralLatticeHomology,integralLoopHomologyClass_opcycles]
  apply congrArg integralEdgeClass
  ext s
  change periodTorusProjection L ((StdSimplex.homeomorphI s).1 • ν.1)=
    periodTorusProjection L (affineSingularEdge 0 ν.1 s)
  rw [affineSingularEdge_apply_weights,smul_zero,zero_add]
  rfl

def integralLatticeHomologyAddHom : L.lattice →+ integralTorusH1 L where
  toFun := integralLatticeHomology L
  map_zero' := by
    apply (ModuleCat.mono_iff_injective ((integralTorusComplex L).homologyι 1)).mp inferInstance
    rw [integralLatticeHomology_opcycles,map_zero,map_zero]
  map_add' ν η := by
    apply (ModuleCat.mono_iff_injective ((integralTorusComplex L).homologyι 1)).mp inferInstance
    rw [integralLatticeHomology_opcycles,map_add,map_add,
      integralLatticeHomology_opcycles,integralLatticeHomology_opcycles]

def integralLatticeHomologyMap : integralLatticeCoefficient L ⟶ integralTorusH1 L :=
  ModuleCat.ofHom {
    toFun := integralLatticeHomologyAddHom L
    map_add' := (integralLatticeHomologyAddHom L).map_add
    map_smul' := fun n v => by
      exact ((integralLatticeHomologyAddHom L).map_zsmul n v).trans
        (int_smul_eq_zsmul (integralTorusH1 L).isModule n
          ((integralLatticeHomologyAddHom L) v)).symm }

theorem integralLatticeHomologyMap_opcycles (ν : L.lattice) :
    (integralTorusComplex L).homologyι 1 (integralLatticeHomologyMap L ν)=
      integralTorusLatticeEdge L ν := integralLatticeHomology_opcycles L ν

theorem integralLatticeHomologyMap_displacement (ν : L.lattice) :
    integralHomologyDisplacement L (integralLatticeHomologyMap L ν)=ν := by
  let f : C(unitInterval,ℂ) := ⟨fun s => (s.1 : ℝ) • ν.1,continuous_subtype_val.smul continuous_const⟩
  exact integralLoopHomologyClass_displacement_lift L 0 (integralStraightLoop L ν) f rfl
    (by simp [f]) ν (by simp [f])

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integralLatticeHomologyAddHom
#print axioms TwoAxisHelicoid.Paper.integralLatticeHomologyMap_displacement
