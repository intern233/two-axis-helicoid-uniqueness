import TwoAxisHelicoid.PaperSingularHomologyCharacter
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! The genuine singular H₁ of the complex plane vanishes. This is obtained
from an actual contraction and functorial singular homology, and will supply
actual two-chains comparing paths with the same endpoints. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial
set_option maxHeartbeats 1000000

abbrev planeSingularComplex := (TopCat.toSSet.obj (TopCat.of ℂ)).chainComplex spinCoefficient

/-- Contracting the plane proves vanishing of the actual mathlib homology. -/
theorem planeSingularH1_isZero : IsZero (planeSingularComplex.homology 1) := by
  let X := TopCat.of ℂ
  let P := TopCat.of Unit
  let F := (singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj spinCoefficient
  let a : X ⟶ P := TopCat.ofHom (ContinuousMap.const ℂ ())
  let b : P ⟶ X := TopCat.ofHom (ContinuousMap.const Unit (0 : ℂ))
  let H : TopCat.Homotopy (𝟙 X) (a ≫ b) := {
    toFun := fun p => (1-(p.1.1 : ℝ)) • p.2
    continuous_toFun := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd
    map_zero_left := by intro z; simp
    map_one_left := by intro z; simp [a,b] }
  have hH : F.map (𝟙 X)=F.map (a ≫ b) :=
    H.congr_homologyMap_singularChainComplexFunctor spinCoefficient 1
  have hP : IsZero (F.obj P) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat (ZMod 2)) 1 spinCoefficient P (by decide)
  have hb : F.map b=0 := hP.eq_of_src _ _
  have he : 𝟙 (F.obj X)=0 := by
    rw [F.map_id,F.map_comp,hb,comp_zero] at hH
    exact hH
  exact (IsZero.iff_id_eq_zero _).mpr he


/-- Every actual singular one-cycle in the plane is the boundary of an
actual singular two-chain. -/
theorem planeSingular_cycle_bounds (c : planeSingularComplex.X 1)
    (hc : planeSingularComplex.d 1 0 c=0) :
    ∃ b : planeSingularComplex.X 2,planeSingularComplex.d 2 1 b=c := by
  have h := (planeSingularComplex.exactAt_iff_isZero_homology 1).mpr planeSingularH1_isZero
  have hs := (planeSingularComplex.exactAt_iff' 2 1 0 (by simp) (by simp)).mp h
  have hh := (CategoryTheory.ShortComplex.moduleCat_exact_iff (planeSingularComplex.sc' 2 1 0)).mp hs
  exact hh c hc

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.planeSingularH1_isZero
#print axioms TwoAxisHelicoid.Paper.planeSingular_cycle_bounds
