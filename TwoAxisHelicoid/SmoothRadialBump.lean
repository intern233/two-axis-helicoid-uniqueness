import TwoAxisHelicoid.RegularizedRadialCutoff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric Function
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

/-- A genuinely smooth radial cutoff, constant on the inner disk.
Using squared radius also makes the center smooth. -/
def smoothRadialBump (R : ℝ) (z : ℂ) : ℝ :=
  (default : ContDiffBump (0:ℝ)) (‖z‖^2/R^2)

def smoothRadialBumpCoefficient (R : ℝ) (z : ℂ) : ℝ :=
  (2/R^2)*deriv (default : ContDiffBump (0:ℝ)) (‖z‖^2/R^2)

theorem smoothRadialBump_smooth (R : ℝ) : ContDiff ℝ ∞ (smoothRadialBump R) :=
  (default : ContDiffBump (0:ℝ)).contDiff.comp ((contDiff_norm_sq ℝ).div_const (R^2))

theorem smoothRadialBump_bounds (R : ℝ) (z : ℂ) :
    0≤smoothRadialBump R z ∧ smoothRadialBump R z≤1 :=
  ⟨(default : ContDiffBump (0:ℝ)).nonneg' _, (default : ContDiffBump (0:ℝ)).le_one⟩

theorem smoothRadialBump_one {R : ℝ} (positive : 0<R) {z : ℂ}
    (inside : ‖z‖≤R) : smoothRadialBump R z=1 := by
  apply (default : ContDiffBump (0:ℝ)).one_of_mem_closedBall
  change dist (‖z‖^2/R^2) 0≤1
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (div_le_one (sq_pos_of_pos positive)).mpr
  exact sq_le_sq₀ (norm_nonneg _) positive.le |>.mpr inside

theorem smoothRadialBump_support {R : ℝ} (positive : 0<R) :
    tsupport (smoothRadialBump R)⊆closedBall (0:ℂ) (2*R) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have member : ‖z‖^2/R^2∈support (default : ContDiffBump (0:ℝ)) := hz
  rw [(default : ContDiffBump (0:ℝ)).support_eq] at member
  change dist (‖z‖^2/R^2) 0<2 at member
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at member
  have square := (div_lt_iff₀ (sq_pos_of_pos positive)).mp member
  rw [mem_closedBall,dist_zero_right]
  nlinarith [norm_nonneg z]

theorem smoothRadialBump_compact {R : ℝ} (positive : 0<R) :
    HasCompactSupport (smoothRadialBump R) :=
  (isCompact_closedBall (0:ℂ) (2*R)).of_isClosed_subset isClosed_closure
    (smoothRadialBump_support positive)

theorem smoothRadialBump_derivative_zero {R : ℝ} (positive : 0<R) {z : ℂ}
    (inside : ‖z‖<R) : fderiv ℝ (smoothRadialBump R) z=0 := by
  have germ : smoothRadialBump R=ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr inside)] with w hw
    exact smoothRadialBump_one positive (mem_ball_zero_iff.mp hw).le
  exact germ.fderiv_eq.trans (by simp)

theorem smoothRadialBump_hasFDerivAt (R : ℝ) (z : ℂ) :
    HasFDerivAt (smoothRadialBump R)
      (smoothRadialBumpCoefficient R z • innerSL ℝ z) z := by
  have innerDerivative : HasFDerivAt (fun w : ℂ => ‖w‖^2/R^2)
      ((2/R^2) • innerSL ℝ z) z := by
    have derivative := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul ((R^2)⁻¹)
    have two : (2 • innerSL ℝ z : ℂ →L[ℝ] ℝ)=(2:ℝ) • innerSL ℝ z := by
      ext v
      simp
      ring
    rw [two] at derivative
    change HasFDerivAt (fun w : ℂ => (R^2)⁻¹*‖w‖^2)
      ((R^2)⁻¹ • ((2:ℝ) • innerSL ℝ z)) z at derivative
    simpa only [smul_smul,div_eq_inv_mul] using derivative
  have derivative := (((show ContDiff ℝ ∞ (default : ContDiffBump (0:ℝ)) from
      (default : ContDiffBump (0:ℝ)).contDiff).differentiable (by simp))
    (‖z‖^2/R^2)).hasDerivAt.comp_hasFDerivAt z innerDerivative
  change HasFDerivAt (smoothRadialBump R)
    (deriv (default : ContDiffBump (0:ℝ)) (‖z‖^2/R^2) •
      ((2/R^2) • innerSL ℝ z)) z at derivative
  simpa only [smul_smul,mul_comm,smoothRadialBumpCoefficient] using derivative

theorem smoothRadialBumpCoefficient_continuous (R : ℝ) :
    Continuous (smoothRadialBumpCoefficient R) :=
  (((show ContDiff ℝ ∞ (default : ContDiffBump (0:ℝ)) from
      (default : ContDiffBump (0:ℝ)).contDiff).continuous_deriv (by simp)).comp
    ((continuous_norm.pow 2).div_const (R^2))).const_mul (2/R^2)

theorem exists_radial_bump_derivative_bound :
    ∃ D : ℝ,0≤D ∧ ∀ x : ℝ,|deriv (default : ContDiffBump (0:ℝ)) x|≤D := by
  obtain ⟨D,bound⟩ := (default : ContDiffBump (0:ℝ)).hasCompactSupport.deriv.exists_bound_of_continuous
    ((show ContDiff ℝ ∞ (default : ContDiffBump (0:ℝ)) from
      (default : ContDiffBump (0:ℝ)).contDiff).continuous_deriv (by simp))
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro x
  have point : |deriv (default : ContDiffBump (0:ℝ)) x|≤D := by
    simpa only [Real.norm_eq_abs] using bound x
  exact point.trans (le_max_left _ _)

/-- Powers of four have disjoint derivative supports. -/
theorem smoothRadialBump_disjoint_derivatives (z : ℂ) :
    Pairwise (fun i j : ℕ => fderiv ℝ (smoothRadialBump ((4:ℝ)^i)) z=0 ∨
      fderiv ℝ (smoothRadialBump ((4:ℝ)^j)) z=0) := by
  have ordered (i j : ℕ) (lt : i<j) :
      fderiv ℝ (smoothRadialBump ((4:ℝ)^i)) z=0 ∨
        fderiv ℝ (smoothRadialBump ((4:ℝ)^j)) z=0 := by
    by_cases zero : fderiv ℝ (smoothRadialBump ((4:ℝ)^i)) z=0
    · exact Or.inl zero
    · right
      have member : z∈tsupport (smoothRadialBump ((4:ℝ)^i)) :=
        tsupport_fderiv_subset ℝ (subset_closure zero)
      have bound : ‖z‖≤2*(4:ℝ)^i := by
        simpa only [mem_closedBall,dist_zero_right] using
          smoothRadialBump_support (by positivity : 0<(4:ℝ)^i) member
      have grows : (4:ℝ)^(i+1)≤4^j :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt lt)
      rw [pow_succ] at grows
      apply smoothRadialBump_derivative_zero (by positivity)
      nlinarith [pow_pos (by norm_num : (0:ℝ)<4) i]
  intro i j distinct
  rcases lt_or_gt_of_ne distinct with lt | gt
  · exact ordered i j lt
  · exact (ordered j i gt).symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.smoothRadialBump_hasFDerivAt
#print axioms TwoAxisHelicoid.smoothRadialBump_disjoint_derivatives
