import TwoAxisHelicoid.PlanarSmallEnergyCutoffs

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set MeasureTheory Function Metric
open scoped ContDiff

theorem planarQuadraticEnergy_split {W v : ℝ × ℝ → ℝ}
    (continuousW : Continuous W) (smooth : ContDiff ℝ ∞ v) (compact : HasCompactSupport v) :
    planarQuadraticEnergy W v=planarQuadraticEnergy (fun _ => 0) v-
      ∫ p, W p*v p^2 := by
  unfold planarQuadraticEnergy
  simpa only [Pi.add_apply,zero_mul,sub_zero] using integral_sub
    ((smooth_compact_planar_derivative_square_integrable smooth compact (1,0)).add
      (smooth_compact_planar_derivative_square_integrable smooth compact (0,1)))
    (smooth_compact_planar_potential_integrable continuousW smooth compact)

/-- Every continuous nonnegative potential on the plane which is
positive at the origin has a smooth compact negative direction. Unlike
the earlier tensor result, the potential may depend on both variables. -/
theorem exists_planar_general_potential_negative_direction {W : ℝ × ℝ → ℝ}
    (continuousW : Continuous W) (nonnegative : ∀ p, 0≤W p) (positive : 0<W 0) :
    ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ planarQuadraticEnergy W v<0 := by
  let b := planarSquareCutoff (1/4)
  have regular := planarSquareCutoff_regular (by norm_num : (0:ℝ)<1/4)
  let mass := ∫ p : ℝ × ℝ, W p*b p^2
  have continuousMass : Continuous (fun p => W p*b p^2) :=
    continuousW.mul (regular.1.continuous.pow 2)
  have integrableMass : Integrable (fun p => W p*b p^2) :=
    smooth_compact_planar_potential_integrable continuousW regular.1 regular.2
  have massPositive : 0<mass := by
    apply integral_pos_of_integrable_nonneg_nonzero continuousMass integrableMass
      (fun p => mul_nonneg (nonnegative p) (sq_nonneg _)) (x := 0)
    have one : b 0=1 := planarSquareCutoff_one (by norm_num) (by simp)
    rw [one,one_pow,mul_one]
    exact positive.ne'
  obtain ⟨v,smooth,compact,_bounds,one,energy⟩ := exists_planar_smooth_cutoff_small_energy massPositive
  have compare (p : ℝ × ℝ) : W p*b p^2≤W p*v p^2 := by
    by_cases zero : b p=0
    · simp only [zero,zero_pow (by decide : 2≠0),mul_zero]
      exact mul_nonneg (nonnegative p) (sq_nonneg _)
    · have near := planarSquareCutoff_support (by norm_num : (0:ℝ)<1/4) (subset_closure zero)
      have small : ‖p‖≤1 := by
        rw [mem_closedBall,dist_zero_right] at near
        linarith
      rw [one p small,one_pow,mul_one]
      have bBounds := planarSquareCutoff_bounds (1/4) p
      have squared : b p^2≤1 := by nlinarith [bBounds.1,bBounds.2]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left squared (nonnegative p)
  have lower : mass≤∫ p, W p*v p^2 := integral_mono integrableMass
    (smooth_compact_planar_potential_integrable continuousW smooth compact) compare
  refine ⟨v,smooth,compact,?_⟩
  rw [planarQuadraticEnergy_split continuousW smooth compact]
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.exists_planar_general_potential_negative_direction
