import TwoAxisHelicoid.CatenoidRadialBounds

namespace TwoAxisHelicoid
open Set

/-- The total selected inverse, including its value off the small
height interval, remains in a fixed bounded interval. -/
theorem catenoidHeightInverse_abs_bound (t : ℝ) : |catenoidHeightInverse t|≤1 := by
  by_cases small : |t|<1/10
  · have interval := (catenoidHeightInverse_spec small).1
    exact abs_le.mpr ⟨by linarith [interval.1],by linarith [interval.2]⟩
  · simp only [catenoidHeightInverse,dite_eq_right small,abs_zero,zero_le_one]

/-- A global spatial bound for the total catenoid scalar; analyticity
is not needed in the central region or outside the comparison cone. -/
theorem physical_norm_le_catenoid_scale (P : Fin 3 → ℝ) :
    ‖coordinateToEuclidean P‖≤3*catenoidLeafScale P+|P 2| := by
  let ρ := catenoidSpatialRadius P
  let u := catenoidHeightInverse (P 2/ρ)
  have positive : 0<Real.cosh u := Real.cosh_pos _
  have upper : Real.cosh u<3 := catenoid_cosh_bound (catenoidHeightInverse_abs_bound _)
  have scaleNonnegative : 0≤catenoidLeafScale P := div_nonneg (norm_nonneg _) positive.le
  have radius : ρ≤3*catenoidLeafScale P := by
    have product : catenoidLeafScale P*Real.cosh u=ρ := div_mul_cancel₀ ρ positive.ne'
    nlinarith
  have triangle : ‖coordinateToEuclidean P‖≤ρ+|P 2| := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))).mp
    rw [physical_norm_catenoid_radius]
    change ρ^2+(P 2)^2≤(ρ+|P 2|)^2
    have cross : 0≤ρ*|P 2| := mul_nonneg (norm_nonneg _) (abs_nonneg _)
    nlinarith [sq_abs (P 2)]
  exact triangle.trans (add_le_add radius (le_refl |P 2|))

/-- Relevant catenoid sublevels in a thin slab stay in a definite
physical ball, without any curvature or graph input. -/
theorem thin_slab_catenoid_sublevel_spatial_bound {P : Fin 3 → ℝ} {r B : ℝ}
    (positive : 0<r) (gap : r<B) (thin : |P 2|≤r/100)
    (level : catenoidLeafScale P≤B) : ‖coordinateToEuclidean P‖<4*B := by
  have bound := physical_norm_le_catenoid_scale P
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_catenoid_sublevel_spatial_bound
