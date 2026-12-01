import TwoAxisHelicoid.SquaredPositivePart
import TwoAxisHelicoid.PlateauOperatorInstances
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Support

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Complex Metric
open scoped Topology ContDiff TwoAxisHelicoid.PlateauOperators

def regularizedRadius (ε : ℝ) (z : ℂ) : ℝ := Real.sqrt (‖z‖^2+ε^2)

theorem regularizedRadius_positive {ε : ℝ} (positive : 0<ε) (z : ℂ) :
    0<regularizedRadius ε z := Real.sqrt_pos.mpr (by positivity)

theorem regularizedRadius_ge_norm (ε : ℝ) (z : ℂ) : ‖z‖≤regularizedRadius ε z := by
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith [sq_nonneg ε])

theorem regularizedRadius_smooth {ε : ℝ} (positive : 0<ε) :
    ContDiff ℝ ∞ (regularizedRadius ε) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).sqrt (fun z => by positivity)

theorem regularizedRadius_hasFDerivAt {ε : ℝ} (positive : 0<ε) (z : ℂ) :
    HasFDerivAt (regularizedRadius ε) ((regularizedRadius ε z)⁻¹ • innerSL ℝ z) z := by
  have derivative := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (ε^2)).sqrt
    (by positivity : ‖z‖^2+ε^2≠0)
  have two : (2 • innerSL ℝ z : ℂ →L[ℝ] ℝ)=(2:ℝ) • innerSL ℝ z := by
    ext v
    simp
    ring
  rw [two] at derivative
  simp only [one_div,smul_smul] at derivative
  have scalar : (2*regularizedRadius ε z)⁻¹*2=(regularizedRadius ε z)⁻¹ := by field_simp
  change HasFDerivAt (regularizedRadius ε)
    (((2*regularizedRadius ε z)⁻¹*2) • innerSL ℝ z) z at derivative
  rwa [scalar] at derivative

/-- A compact radial C1 cutoff whose center is genuinely smooth.
The squared positive part supplies the C1 matching at its outer edge. -/
def regularizedRadialCutoff (R ε : ℝ) (z : ℂ) : ℝ :=
  squaredPositivePart (1-regularizedRadius ε z/R)

theorem regularizedRadialCutoff_c1 (R : ℝ) {ε : ℝ} (positive : 0<ε) :
    ContDiff ℝ 1 (regularizedRadialCutoff R ε) :=
  squaredPositivePart_c1.comp (contDiff_const.sub
    (((regularizedRadius_smooth positive).of_le (by simp)).div_const R))

theorem regularizedRadialCutoff_hasFDerivAt (R : ℝ) {ε : ℝ}
    (positive : 0<ε) (z : ℂ) :
    HasFDerivAt (regularizedRadialCutoff R ε)
      ((-2*max (1-regularizedRadius ε z/R) 0/R/regularizedRadius ε z) • innerSL ℝ z) z := by
  have divided : HasFDerivAt (fun w : ℂ => regularizedRadius ε w/R)
      ((R⁻¹*(regularizedRadius ε z)⁻¹) • innerSL ℝ z) z := by
    have scaled := (regularizedRadius_hasFDerivAt positive z).const_smul (R⁻¹)
    change HasFDerivAt (fun w : ℂ => R⁻¹*regularizedRadius ε w)
      (R⁻¹ • ((regularizedRadius ε z)⁻¹ • innerSL ℝ z)) z at scaled
    simpa only [smul_smul,div_eq_inv_mul] using scaled
  have inner := (hasFDerivAt_const (1:ℝ) z).sub divided
  have chain := (squaredPositivePart_hasDerivAt (1-regularizedRadius ε z/R)).comp_hasFDerivAt z inner
  change HasFDerivAt (regularizedRadialCutoff R ε)
    ((2*max (1-regularizedRadius ε z/R) 0) •
      (0-(R⁻¹*(regularizedRadius ε z)⁻¹) • innerSL ℝ z)) z at chain
  have linear : ((2*max (1-regularizedRadius ε z/R) 0) •
      (0-(R⁻¹*(regularizedRadius ε z)⁻¹) • innerSL ℝ z) : ℂ →L[ℝ] ℝ)=
      (-2*max (1-regularizedRadius ε z/R) 0/R/regularizedRadius ε z) • innerSL ℝ z := by
    ext v
    simp only [_root_.smul_apply,_root_.sub_apply,
      _root_.zero_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rwa [linear] at chain

theorem regularizedRadialCutoff_support {R ε : ℝ} (positiveR : 0<R) :
    tsupport (regularizedRadialCutoff R ε)⊆closedBall (0:ℂ) R := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra outside
  have lower := regularizedRadius_ge_norm ε z
  have ratio : 1≤regularizedRadius ε z/R := (le_div_iff₀ positiveR).mpr (by linarith)
  have zero : regularizedRadialCutoff R ε z=0 := by
    simp only [regularizedRadialCutoff,squaredPositivePart,max_eq_right (by linarith :
      1-regularizedRadius ε z/R≤0),zero_pow (by decide : 2≠0)]
  exact hz zero

theorem regularizedRadialCutoff_compact {R ε : ℝ} (positiveR : 0<R) :
    HasCompactSupport (regularizedRadialCutoff R ε) :=
  (isCompact_closedBall (0:ℂ) R).of_isClosed_subset isClosed_closure
    (regularizedRadialCutoff_support positiveR)

theorem regularizedRadialCutoff_value_bounds {R ε : ℝ} (positiveR : 0<R) (z : ℂ) :
    0≤regularizedRadialCutoff R ε z ∧ regularizedRadialCutoff R ε z≤1 := by
  have rho : 0≤regularizedRadius ε z := Real.sqrt_nonneg _
  have bound : max (1-regularizedRadius ε z/R) 0≤1 := by
    apply max_le
    · exact sub_le_self _ (div_nonneg rho positiveR.le)
    · norm_num
  dsimp [regularizedRadialCutoff,squaredPositivePart]
  constructor
  · positivity
  · nlinarith [le_max_right (1-regularizedRadius ε z/R) 0]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regularizedRadialCutoff_hasFDerivAt
#print axioms TwoAxisHelicoid.regularizedRadialCutoff_compact
