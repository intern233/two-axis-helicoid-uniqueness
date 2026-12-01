import TwoAxisHelicoid.CatenoidSublevelSpatialBound

namespace TwoAxisHelicoid
open Set

private theorem catenoid_half_cosh_bound : Real.cosh (1/2)<31/25 := by
  have negative : Real.exp (-1)≤1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (by norm_num : (-1:ℝ)≤0)
  have upper : Real.cosh 1<2 := by
    rw [Real.cosh_eq]
    linarith [Real.exp_one_lt_three]
  have double := Real.cosh_two_mul (1/2:ℝ)
  rw [show (2:ℝ)*(1/2)=1 by norm_num] at double
  have difference := Real.cosh_sq_sub_sinh_sq (1/2:ℝ)
  nlinarith [Real.cosh_pos (1/2:ℝ)]

/-- The selected catenoid leaves have radial factor below 31/25.
The bound is proved for the total scalar, including its central
default value, so no foliation-domain assumption is hidden here. -/
theorem catenoid_selected_cosh_bound (t : ℝ) :
    Real.cosh (catenoidHeightInverse t)<31/25 := by
  have small : |catenoidHeightInverse t|≤1/2 := by
    by_cases h : |t|<1/10
    · have bounds := (catenoidHeightInverse_spec h).1
      exact abs_le.mpr ⟨by linarith [bounds.1],bounds.2.le⟩
    · simp only [catenoidHeightInverse,dite_eq_right h,abs_zero]
      norm_num
  have half : Real.cosh (catenoidHeightInverse t)≤Real.cosh (1/2:ℝ) :=
    Real.cosh_le_cosh.mpr (by
      simpa only [abs_of_pos (by norm_num : (0:ℝ)<1/2)] using small)
  exact half.trans_lt catenoid_half_cosh_bound

theorem physical_norm_le_precise_catenoid_scale (P : Fin 3 → ℝ) :
    ‖coordinateToEuclidean P‖≤(31/25)*catenoidLeafScale P+|P 2| := by
  let ρ := catenoidSpatialRadius P
  let u := catenoidHeightInverse (P 2/ρ)
  have positive : 0<Real.cosh u := Real.cosh_pos _
  have upper : Real.cosh u<31/25 := catenoid_selected_cosh_bound _
  have scaleNonnegative : 0≤catenoidLeafScale P := div_nonneg (norm_nonneg _) positive.le
  have radius : ρ≤(31/25)*catenoidLeafScale P := by
    have product : catenoidLeafScale P*Real.cosh u=ρ := div_mul_cancel₀ ρ positive.ne'
    nlinarith
  have triangle : ‖coordinateToEuclidean P‖≤ρ+|P 2| := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))).mp
    rw [physical_norm_catenoid_radius]
    change ρ^2+(P 2)^2≤(ρ+|P 2|)^2
    have cross : 0≤ρ*|P 2| := mul_nonneg (norm_nonneg _) (abs_nonneg _)
    nlinarith [sq_abs (P 2)]
  exact triangle.trans (add_le_add radius (le_refl |P 2|))

/-- In the thin slab, the closed catenoid sublevel lies in the
physical ball of radius 5B/4. This is the size needed in the
subsequent separated-branches construction. -/
theorem thin_slab_catenoid_sublevel_precise_bound {P : Fin 3 → ℝ} {r B : ℝ}
    (_positive : 0<r) (gap : r<B) (thin : |P 2|≤r/100)
    (level : catenoidLeafScale P≤B) : ‖coordinateToEuclidean P‖<5*B/4 := by
  have bound := physical_norm_le_precise_catenoid_scale P
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_catenoid_sublevel_precise_bound
