import TwoAxisHelicoid.PaperSingularHomologyCharacter
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! Integral coefficients, not mod-two coefficients: the actual singular
H₁ of the plane vanishes, and every integral singular one-cycle bounds. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

abbrev integralCoefficient := ModuleCat.of ℤ ℤ
abbrev integralPlaneComplex := (TopCat.toSSet.obj (TopCat.of ℂ)).chainComplex integralCoefficient

theorem integralPlaneH1_isZero : IsZero (integralPlaneComplex.homology 1) := by
  let X := TopCat.of ℂ
  let P := TopCat.of Unit
  let F := (singularHomologyFunctor (ModuleCat ℤ) 1).obj integralCoefficient
  let a : X ⟶ P := TopCat.ofHom (ContinuousMap.const ℂ ())
  let b : P ⟶ X := TopCat.ofHom (ContinuousMap.const Unit (0 : ℂ))
  let H : TopCat.Homotopy (𝟙 X) (a ≫ b) := {
    toFun := fun p => (1-(p.1.1 : ℝ)) • p.2
    continuous_toFun := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd
    map_zero_left := by intro z; simp
    map_one_left := by intro z; simp [a,b] }
  have hH : F.map (𝟙 X)=F.map (a ≫ b) :=
    H.congr_homologyMap_singularChainComplexFunctor integralCoefficient 1
  have hP : IsZero (F.obj P) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat ℤ) 1 integralCoefficient P (by decide)
  have hb : F.map b=0 := hP.eq_of_src _ _
  have he : 𝟙 (F.obj X)=0 := by
    rw [F.map_id,F.map_comp,hb,comp_zero] at hH
    exact hH
  exact (IsZero.iff_id_eq_zero _).mpr he

theorem integralPlane_cycle_bounds (c : integralPlaneComplex.X 1)
    (hc : integralPlaneComplex.d 1 0 c=0) :
    ∃ b : integralPlaneComplex.X 2,integralPlaneComplex.d 2 1 b=c := by
  have h := (integralPlaneComplex.exactAt_iff_isZero_homology 1).mpr integralPlaneH1_isZero
  have hs := (integralPlaneComplex.exactAt_iff' 2 1 0 (by simp) (by simp)).mp h
  exact (CategoryTheory.ShortComplex.moduleCat_exact_iff
    (integralPlaneComplex.sc' 2 1 0)).mp hs c hc

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integralPlaneH1_isZero
#print axioms TwoAxisHelicoid.Paper.integralPlane_cycle_bounds
