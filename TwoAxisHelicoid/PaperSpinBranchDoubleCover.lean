import TwoAxisHelicoid.PaperBranchModelGaussSum
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Function
open scoped Topology

/-- Square-free polynomial and the affine two-sheeted curve attached to an
actual finite set of branch values. -/
def spinBranchPolynomial (S : Finset ℂ) (z : ℂ) : ℂ := ∏ e∈S,(z-e)

def spinBranchAffineCurve (S : Finset ℂ) : Set (ℂ × ℂ) := {x | x.2^2=spinBranchPolynomial S x.1}

theorem spinBranchPolynomial_analytic (S : Finset ℂ) (z : ℂ) : AnalyticAt ℂ (spinBranchPolynomial S) z := by
  unfold spinBranchPolynomial
  fun_prop

theorem spinBranchPolynomial_ne_zero (S : Finset ℂ) (z : ℂ) : spinBranchPolynomial S z≠0 ↔ z∉S := by
  classical
  simp [spinBranchPolynomial,Finset.prod_ne_zero_iff,sub_ne_zero]

theorem spinBranchPolynomial_factor (S : Finset ℂ) {e : ℂ} (h : e∈S) (z : ℂ) :
    spinBranchPolynomial S z=(z-e)*spinBranchPolynomial (S.erase e) z :=
  (Finset.mul_prod_erase S (fun a=>z-a) h).symm

/-- The analytic branch through a chosen nonzero square root, normalized to
the principal square root near one. -/
def spinBranchLocalSquareRoot (S : Finset ℂ) (x y z : ℂ) : ℂ :=
  y*Complex.sqrt (spinBranchPolynomial S z/spinBranchPolynomial S x)

theorem spinBranchLocalSquareRoot_point {S : Finset ℂ} {x y : ℂ} (away : x∉S) :
    spinBranchLocalSquareRoot S x y x=y := by
  simp [spinBranchLocalSquareRoot,(spinBranchPolynomial_ne_zero S x).mpr away]

theorem spinBranchLocalSquareRoot_square {S : Finset ℂ} {x y : ℂ} (away : x∉S)
    (curve : (x,y)∈spinBranchAffineCurve S) (z : ℂ) :
    spinBranchLocalSquareRoot S x y z^2=spinBranchPolynomial S z := by
  have den := (spinBranchPolynomial_ne_zero S x).mpr away
  change y^2=spinBranchPolynomial S x at curve
  rw [spinBranchLocalSquareRoot,mul_pow,complex_sqrt_square,curve]
  field_simp

theorem spinBranchLocalSquareRoot_analytic {S : Finset ℂ} {x y : ℂ} (away : x∉S) :
    AnalyticAt ℂ (spinBranchLocalSquareRoot S x y) x := by
  have den := (spinBranchPolynomial_ne_zero S x).mpr away
  have slit : spinBranchPolynomial S x/spinBranchPolynomial S x∈Complex.slitPlane := by simp [den]
  have loc := Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds slit)
  let q := fun z=>spinBranchPolynomial S z/spinBranchPolynomial S x
  have hq : AnalyticAt ℂ q x := (spinBranchPolynomial_analytic S x).div_const
  exact analyticAt_const.mul (loc.comp (f:=q) hq)

/-- A parameter at a finite branch point. The base coordinate has exactly
ramification order two, and the sheet involution sends w to -w. -/
def spinBranchRamificationUnit (S : Finset ℂ) (e z : ℂ) : ℂ :=
  spinBranchLocalSquareRoot (S.erase e) e (Complex.sqrt (spinBranchPolynomial (S.erase e) e)) z

theorem spinBranchRamificationUnit_properties (S : Finset ℂ) (e : ℂ) :
    AnalyticAt ℂ (spinBranchRamificationUnit S e) e ∧ spinBranchRamificationUnit S e e≠0 ∧
      ∀ z,spinBranchRamificationUnit S e z^2=spinBranchPolynomial (S.erase e) z := by
  classical
  have h : e∉S.erase e := Finset.notMem_erase _ _
  have nz := (spinBranchPolynomial_ne_zero _ _).mpr h
  have sq := complex_sqrt_square (spinBranchPolynomial (S.erase e) e)
  refine ⟨spinBranchLocalSquareRoot_analytic h,?_,spinBranchLocalSquareRoot_square h sq⟩
  rw [spinBranchRamificationUnit,spinBranchLocalSquareRoot_point h]
  exact fun zero=>nz (by simpa [zero] using sq.symm)

def spinBranchRamificationParam (S : Finset ℂ) (e w : ℂ) : ℂ × ℂ :=
  (e+w^2,w*spinBranchRamificationUnit S e (e+w^2))

theorem spinBranchRamificationParam_on_curve (S : Finset ℂ) {e : ℂ} (h : e∈S) (w : ℂ) :
    spinBranchRamificationParam S e w∈spinBranchAffineCurve S := by
  change (w*spinBranchRamificationUnit S e (e+w^2))^2=spinBranchPolynomial S (e+w^2)
  rw [mul_pow,(spinBranchRamificationUnit_properties S e).2.2,spinBranchPolynomial_factor S h,add_sub_cancel_left]

/-- Geometric finite-plane conditions on a meromorphic scalar section of the
branch divisor. Its possible simple poles are measured in the actual
ramification parameter w, rather than in the singular base coordinate. -/
def SpinBranchFiniteSection (S D : Finset ℂ) (s : ℂ→ℂ→ℂ) : Prop :=
  (∀ x∉S,∀ y,(x,y)∈spinBranchAffineCurve S →
    AnalyticAt ℂ (fun z=>s z (spinBranchLocalSquareRoot S x y z)) x) ∧
  (∀ e∈S,∃ h : ℂ→ℂ,AnalyticAt ℂ h 0 ∧ ∀ᶠ w in 𝓝[≠] (0:ℂ),
    s (spinBranchRamificationParam S e w).1 (spinBranchRamificationParam S e w).2=
      if e∈D then h w/w else h w)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinBranchLocalSquareRoot_analytic
#print axioms TwoAxisHelicoid.Paper.spinBranchRamificationUnit_properties
#print axioms TwoAxisHelicoid.Paper.spinBranchRamificationParam_on_curve

