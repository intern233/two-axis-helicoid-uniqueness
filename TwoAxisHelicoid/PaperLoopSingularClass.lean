import TwoAxisHelicoid.PaperSingularHomologyCharacter
import TwoAxisHelicoid.PaperMultiplierSpinCharacter

/-! Actual loops as genuine singular one-cycles, with the multiplier
monodromy computed by the induced map on mathlib's singular homology. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1200000

variable (L : PeriodPair)

def torusLoopSingularSimplex {x : PeriodTorus L} (γ : Path x x) :
    (torusSingularSet L) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋1⦌)).symm
    (γ.toContinuousMap.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩)

theorem torusLoopSingularSimplex_faces {x : PeriodTorus L} (γ : Path x x) :
    (torusSingularSet L).δ 0 (torusLoopSingularSimplex L γ)=
      (torusSingularSet L).δ 1 (torusLoopSingularSimplex L γ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋0⦌)).injective
  have hf (i : Fin 2) :
      (TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋0⦌))
        ((torusSingularSet L).δ i (torusLoopSingularSimplex L γ))=
        ((TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋1⦌))
          (torusLoopSingularSimplex L γ)).comp (singularSimplexFace i) := rfl
  rw [hf,hf]
  ext t
  have ht : t=StdSimplex.single 0 := by
    apply StdSimplex.ext
    ext j
    have hj : j=0 := Fin.eq_zero j
    subst j
    simp
  subst t
  simp [torusLoopSingularSimplex,singularSimplexFace,StdSimplex.map_single,Fin.succAbove]

theorem torusLoopSingularSimplex_cycle {x : PeriodTorus L} (γ : Path x x) :
    (torusSingularSet L).ιChainComplex (R:=spinCoefficient) (torusLoopSingularSimplex L γ) ≫
      (torusSingularComplex L).d 1 0=0 := by
  rw [SSet.ιChainComplex_d,Fin.sum_univ_two,torusLoopSingularSimplex_faces]
  simp

def torusLoopHomologyMap {x : PeriodTorus L} (γ : Path x x) :
    spinCoefficient ⟶ torusSingularH1 L :=
  (torusSingularComplex L).liftCycles
    ((torusSingularSet L).ιChainComplex (torusLoopSingularSimplex L γ)) 0 (by simp)
      (torusLoopSingularSimplex_cycle L γ) ≫ (torusSingularComplex L).homologyπ 1

def torusLoopHomologyClass {x : PeriodTorus L} (γ : Path x x) : torusSingularH1 L :=
  torusLoopHomologyMap L γ 1

theorem torusLoopHomologyMap_character (χ : L.lattice →+ ZMod 2)
    {x : PeriodTorus L} (γ : Path x x) :
    torusLoopHomologyMap L γ ≫ singularHomologyCharacter L χ=
      singularCharacterValue L χ (torusLoopSingularSimplex L γ) • (𝟙 spinCoefficient) := by
  unfold torusLoopHomologyMap
  rw [Category.assoc,singularHomologyCharacter_cycles,← Category.assoc,
    HomologicalComplex.liftCycles_i,singularCharacterCochain_ι]

theorem torusLoopHomologyClass_character (χ : L.lattice →+ ZMod 2)
    {x : PeriodTorus L} (γ : Path x x) :
    singularHomologyCharacter L χ (torusLoopHomologyClass L γ)=
      singularCharacterValue L χ (torusLoopSingularSimplex L γ) := by
  have h := congrArg (fun f : spinCoefficient ⟶ spinCoefficient => f 1)
    (torusLoopHomologyMap_character L χ γ)
  simpa [torusLoopHomologyClass] using h


theorem torusLoopHomologyClass_character_lift (χ : L.lattice →+ ZMod 2)
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (f : C(unitInterval,ℂ)) (hf : periodTorusProjection L ∘ f=γ)
    (h0 : f 0=z) (ν : L.lattice) (h1 : f 1=z+ν.1) :
    singularHomologyCharacter L χ (torusLoopHomologyClass L γ)=χ ν := by
  rw [torusLoopHomologyClass_character]
  unfold singularCharacterValue torusLoopSingularSimplex
  rw [Equiv.apply_symm_apply]
  let F := f.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩
  have hF : periodTorusProjection L ∘ F=
      γ.toContinuousMap.comp ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩ := by
    funext s
    exact congrFun hf (StdSimplex.homeomorphI s)
  rw [singularCharacter_eq_lift L χ _ F hF,← map_sub]
  congr 1
  apply Subtype.ext
  change (f (StdSimplex.homeomorphI (.single 1))-
      torusVertexLift L (γ (StdSimplex.homeomorphI (.single 1))))-
    (f (StdSimplex.homeomorphI (.single 0))-
      torusVertexLift L (γ (StdSimplex.homeomorphI (.single 0))))=ν.1
  rw [StdSimplex.homeomorphI_single_one,StdSimplex.homeomorphI_single_zero,
    γ.source,γ.target,h0,h1]
  ring

/-- The actual covering monodromy factors through genuine singular H₁. -/
theorem torusLoopHomologyClass_character_monodromy (χ : L.lattice →+ ZMod 2)
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z)) :
    singularHomologyCharacter L χ (torusLoopHomologyClass L γ)=
      (torusSignCharacter L χ z (.of (.mk γ))).toAdd := by
  obtain ⟨f,ν,hf,h0,h1⟩ := periodTorus_loop_plane_lift L z γ
  rw [torusSignCharacter_of_lift L χ z γ f hf h0 ν h1]
  exact torusLoopHomologyClass_character_lift L χ z γ f hf h0 ν h1

/-- Literal positive square lifts, expressed through the actual homology
class of the loop rather than a replacement lattice-labelled H₁. -/
theorem closedPositiveDirectionLift_iff_singular_homology (χ : L.lattice →+ ZMod 2)
    (z : ℂ) (γ : Path (periodTorusProjection L z) (periodTorusProjection L z))
    (w : C(unitInterval,Circle)) (hw : w 1=w 0) :
    HasClosedPositiveDirectionLift L χ γ w ↔
      (circleLoopWinding w hw : ZMod 2)=
        singularHomologyCharacter L χ (torusLoopHomologyClass L γ) := by
  rw [torusLoopHomologyClass_character_monodromy]
  exact closedPositiveDirectionLift_iff_fundamental_character L χ z γ w hw

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torusLoopSingularSimplex_cycle
#print axioms TwoAxisHelicoid.Paper.torusLoopHomologyClass_character
#print axioms TwoAxisHelicoid.Paper.torusLoopHomologyClass_character_monodromy
#print axioms TwoAxisHelicoid.Paper.closedPositiveDirectionLift_iff_singular_homology
