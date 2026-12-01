import TwoAxisHelicoid.PaperTorusSingularStraightEdges

/-! Actual straight-loop classes and their true singular H₁ coordinates.
The inverse basis map is constructed from genuine cycles; generation of all
cycles is proved separately by the vertex-correction identity. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1400000

variable (L : PeriodPair)

def torusStraightLoop (ν : L.lattice) :
    Path (periodTorusProjection L 0) (periodTorusProjection L 0) where
  toFun s := periodTorusProjection L ((s.1 : ℝ) • ν.1)
  continuous_toFun := QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by
    change periodTorusProjection L ((1 : ℝ) • ν.1)=periodTorusProjection L 0
    simpa using periodTorusProjection_add_lattice L 0 ν.1 ν.2

theorem torusStraightLoop_character (χ : L.lattice →+ ZMod 2) (ν : L.lattice) :
    singularHomologyCharacter L χ (torusLoopHomologyClass L (torusStraightLoop L ν))=χ ν := by
  let f : C(unitInterval,ℂ) := ⟨fun s => (s.1 : ℝ) • ν.1,continuous_subtype_val.smul continuous_const⟩
  exact torusLoopHomologyClass_character_lift L χ 0 (torusStraightLoop L ν) f rfl
    (by simp [f]) ν (by simp [f])

theorem torusLoopHomologyClass_opcycles {x : PeriodTorus L} (γ : Path x x) :
    (torusSingularComplex L).homologyι 1 (torusLoopHomologyClass L γ)=
      singularEdgeClass (γ.toContinuousMap.comp
        ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩) := by
  have h : torusLoopHomologyMap L γ ≫ (torusSingularComplex L).homologyι 1=
      (torusSingularSet L).ιChainComplex (torusLoopSingularSimplex L γ) ≫
        (torusSingularComplex L).pOpcycles 1 := by
    unfold torusLoopHomologyMap
    rw [Category.assoc,HomologicalComplex.homology_π_ι,← Category.assoc,HomologicalComplex.liftCycles_i]
  exact congrArg (fun f : spinCoefficient ⟶ (torusSingularComplex L).opcycles 1 => f 1) h

theorem torusStraightLoop_opcycles (ν : L.lattice) :
    (torusSingularComplex L).homologyι 1 (torusLoopHomologyClass L (torusStraightLoop L ν))=
      torusLatticeEdge L ν := by
  rw [torusLoopHomologyClass_opcycles]
  apply congrArg singularEdgeClass
  ext s
  change periodTorusProjection L ((StdSimplex.homeomorphI s).1 • ν.1)=
    periodTorusProjection L (affineSingularEdge 0 ν.1 s)
  rw [affineSingularEdge_apply_weights,smul_zero,zero_add]
  rfl

def torusH1Generator (i : Fin 2) : torusSingularH1 L :=
  torusLoopHomologyClass L (torusStraightLoop L (periodGeneratorPeriod L i))

theorem torusH1Generator_character (χ : L.lattice →+ ZMod 2) (i : Fin 2) :
    singularHomologyCharacter L χ (torusH1Generator L i)=χ (periodGeneratorPeriod L i) :=
  torusStraightLoop_character L χ _

theorem torusH1Generator_opcycles (i : Fin 2) :
    (torusSingularComplex L).homologyι 1 (torusH1Generator L i)=
      torusLatticeEdge L (periodGeneratorPeriod L i) := torusStraightLoop_opcycles L _

def torusH1Coordinates : torusSingularH1 L →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  (singularHomologyCharacter L (latticeCharacterFromPair L (1,0))).hom.prod
    (singularHomologyCharacter L (latticeCharacterFromPair L (0,1))).hom

def torusH1FromCoordinates : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] torusSingularH1 L where
  toFun v := v.1 • torusH1Generator L 0+v.2 • torusH1Generator L 1
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' r v := by simp [smul_add,smul_smul]

theorem torusH1Coordinates_generators (i : Fin 2) :
    torusH1Coordinates L (torusH1Generator L i)=if i=0 then (1,0) else (0,1) := by
  change (singularHomologyCharacter L (latticeCharacterFromPair L (1,0)) (torusH1Generator L i),
      singularHomologyCharacter L (latticeCharacterFromPair L (0,1)) (torusH1Generator L i))=_
  rw [torusH1Generator_character,torusH1Generator_character]
  fin_cases i <;> simp [latticeCharacterFromPair,periodGeneratorPeriod]

theorem torusH1Coordinates_rightInverse :
    Function.RightInverse (torusH1FromCoordinates L) (torusH1Coordinates L) := by
  intro v
  simp [torusH1FromCoordinates,torusH1Coordinates_generators]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusStraightLoop_opcycles
#print axioms TwoAxisHelicoid.Paper.torusH1Coordinates_rightInverse
