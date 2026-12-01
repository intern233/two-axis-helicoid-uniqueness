import TwoAxisHelicoid.PaperSingularCharacter
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.Basic

/-! A genuine singular-homology character, on mathlib's singular H₁ with
F₂ coefficients. The map is constructed from a cochain and its actual
coboundary identity, not from renaming the fundamental group. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial
set_option maxHeartbeats 1000000

variable (L : PeriodPair)

abbrev torusSingularSet := TopCat.toSSet.obj (TopCat.of (PeriodTorus L))
abbrev spinCoefficient := ModuleCat.of (ZMod 2) (ZMod 2)
abbrev torusSingularComplex := (torusSingularSet L).chainComplex spinCoefficient

/-- This is exactly mathlib's singular homology functor, in degree one. -/
abbrev torusSingularH1 := (torusSingularComplex L).homology 1

theorem torusSingularH1_eq_functor : torusSingularH1 L=
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient).obj
      (TopCat.of (PeriodTorus L)) := rfl

def singularCharacterValue (χ : L.lattice →+ ZMod 2) (σ : (torusSingularSet L) _⦋1⦌) : ZMod 2 :=
  singularCharacter L χ ((TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋1⦌)) σ)

theorem singularCharacterValue_coboundary (χ : L.lattice →+ ZMod 2)
    (σ : (torusSingularSet L) _⦋2⦌) :
    singularCharacterValue L χ ((torusSingularSet L).δ 0 σ)-
      singularCharacterValue L χ ((torusSingularSet L).δ 1 σ)+
      singularCharacterValue L χ ((torusSingularSet L).δ 2 σ)=0 := by
  let τ := (TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋2⦌)) σ
  have face (i : Fin 3) :
      (TopCat.toSSetObjEquiv (TopCat.of (PeriodTorus L)) (.op ⦋1⦌))
        ((torusSingularSet L).δ i σ)=τ.comp (singularSimplexFace i) := rfl
  unfold singularCharacterValue
  rw [face,face,face]
  exact singularCharacter_triangle L χ τ

/-- Linear cochain on the actual coproduct of singular one-simplices. -/
def singularCharacterCochain (χ : L.lattice →+ ZMod 2) :
    (torusSingularComplex L).X 1 ⟶ spinCoefficient :=
  Sigma.desc (fun σ => singularCharacterValue L χ σ • (𝟙 spinCoefficient))

@[reassoc (attr := simp)]
theorem singularCharacterCochain_ι (χ : L.lattice →+ ZMod 2)
    (σ : (torusSingularSet L) _⦋1⦌) :
    (torusSingularSet L).ιChainComplex σ ≫ singularCharacterCochain L χ=
      singularCharacterValue L χ σ • (𝟙 spinCoefficient) := by
  simp [singularCharacterCochain,SSet.ιChainComplex]

theorem singularCharacterCochain_boundary (χ : L.lattice →+ ZMod 2) :
    (torusSingularComplex L).d 2 1 ≫ singularCharacterCochain L χ=0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc,SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp,Preadditive.zsmul_comp,
    singularCharacterCochain_ι,comp_zero]
  rw [Fin.sum_univ_three]
  norm_num
  rw [← sub_eq_add_neg,← sub_smul,← add_smul,singularCharacterValue_coboundary,zero_smul]

/-- Descend the closed cochain through the true homology quotient. -/
def singularHomologyCharacter (χ : L.lattice →+ ZMod 2) :
    torusSingularH1 L ⟶ spinCoefficient :=
  (torusSingularComplex L).homologyι 1 ≫
    (torusSingularComplex L).descOpcycles (singularCharacterCochain L χ) 2 (by simp)
      (singularCharacterCochain_boundary L χ)

/-- On actual cycles, the induced map is evaluation of the cochain. -/
theorem singularHomologyCharacter_cycles (χ : L.lattice →+ ZMod 2) :
    (torusSingularComplex L).homologyπ 1 ≫ singularHomologyCharacter L χ=
      (torusSingularComplex L).iCycles 1 ≫ singularCharacterCochain L χ := by
  change (torusSingularComplex L).homologyπ 1 ≫
    ((torusSingularComplex L).homologyι 1 ≫
      (torusSingularComplex L).descOpcycles (singularCharacterCochain L χ) 2 (by simp)
        (singularCharacterCochain_boundary L χ))=_
  rw [← Category.assoc,HomologicalComplex.homology_π_ι,Category.assoc,HomologicalComplex.p_descOpcycles]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.singularCharacterCochain_boundary
#print axioms TwoAxisHelicoid.Paper.singularHomologyCharacter
#print axioms TwoAxisHelicoid.Paper.singularHomologyCharacter_cycles
