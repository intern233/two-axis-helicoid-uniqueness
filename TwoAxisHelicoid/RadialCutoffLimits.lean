import TwoAxisHelicoid.RadialCutoffMetricControl

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Complex
open scoped Topology ContDiff TwoAxisHelicoid.PlateauOperators

theorem regularizedRadius_tendsto_zero (z : ℂ) :
    Tendsto (fun ε : ℝ => regularizedRadius ε z) (𝓝 0) (𝓝 ‖z‖) := by
  have continuousR : Continuous (fun ε : ℝ => Real.sqrt (‖z‖^2+ε^2)) := by fun_prop
  simpa only [regularizedRadius,zero_pow (by decide : 2≠0),add_zero,
    Real.sqrt_sq (norm_nonneg _)] using continuousR.tendsto 0

theorem regularizedRadialCutoff_tendsto {ε : ℕ → ℝ}
    (vanishes : Tendsto ε atTop (𝓝 0)) (R : ℝ) (z : ℂ) :
    Tendsto (fun n => regularizedRadialCutoff R (ε n) z) atTop
      (𝓝 ((max (1-‖z‖/R) 0)^2)) := by
  have radial := (regularizedRadius_tendsto_zero z).comp vanishes
  exact ((tendsto_const_nhds.sub (radial.div_const R)).max tendsto_const_nhds).pow 2

theorem regularizedRadialCutoff_radial_slope_tendsto
    {ε : ℕ → ℝ} (vanishes : Tendsto ε atTop (𝓝 0))
    {R r : ℝ} (positiveR : 0<R) (positiveRadii : 0<r) (inside : r≤R) :
    Tendsto (fun n => radialCutoffGradientCoefficient R (ε n) (r:ℂ)*r) atTop
      (𝓝 (-2*(1-r/R)/R)) := by
  have radial : Tendsto (fun n => regularizedRadius (ε n) (r:ℂ)) atTop (𝓝 r) := by
    simpa only [Function.comp_def,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positiveRadii] using
      (regularizedRadius_tendsto_zero (r:ℂ)).comp vanishes
  have profile := ((tendsto_const_nhds (x := (1:ℝ))).sub (radial.div_const R)).max
    (tendsto_const_nhds (x := (0:ℝ)))
  have numerator := ((tendsto_const_nhds (x := (-2:ℝ))).mul profile).div_const R
  have result := (numerator.div radial positiveRadii.ne').mul_const r
  have nonnegative : 0≤1-r/R := by
    have ratio := (div_le_one positiveR).mpr inside
    linarith
  have cancel : ((-2:ℝ)*max (1-r/R) 0/R/r)*r=-2*(1-r/R)/R := by
    rw [max_eq_left nonnegative]
    field_simp
  simpa only [Pi.div_apply,radialCutoffGradientCoefficient,cancel] using result

theorem regularizedRadialCutoff_radial_value_tendsto
    {ε : ℕ → ℝ} (vanishes : Tendsto ε atTop (𝓝 0))
    {R r : ℝ} (positiveR : 0<R) (nonnegativeRadii : 0≤r) (inside : r≤R) :
    Tendsto (fun n => regularizedRadialCutoff R (ε n) (r:ℂ)) atTop
      (𝓝 ((1-r/R)^2)) := by
  have nonnegative : 0≤1-r/R := by
    have ratio := (div_le_one positiveR).mpr inside
    linarith
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nonnegativeRadii,
    max_eq_left nonnegative] using regularizedRadialCutoff_tendsto vanishes R (r:ℂ)

theorem regularizedRadialCutoff_radial_slope_bound
    {R ε r : ℝ} (positiveR : 0<R) (positiveε : 0<ε) :
    |radialCutoffGradientCoefficient R ε (r:ℂ)*r|≤2/R := by
  rw [abs_mul]
  simpa only [Complex.norm_real,Real.norm_eq_abs] using
    radialCutoffGradientCoefficient_bound positiveR positiveε (r:ℂ)

theorem regularizedRadialCutoff_radial_slope_continuous
    (R : ℝ) {ε : ℝ} (positiveε : 0<ε) :
    Continuous (fun r : ℝ => radialCutoffGradientCoefficient R ε (r:ℂ)*r) := by
  have radiusContinuous : Continuous (fun r : ℝ => regularizedRadius ε (r:ℂ)) :=
    (regularizedRadius_smooth positiveε).continuous.comp Complex.continuous_ofReal
  have nonzero : ∀ r : ℝ,regularizedRadius ε (r:ℂ)≠0 :=
    fun r => (regularizedRadius_positive positiveε (r:ℂ)).ne'
  exact ((((continuous_const.mul ((continuous_const.sub (radiusContinuous.div_const R)).max
    continuous_const)).div_const R).div radiusContinuous nonzero).mul continuous_id)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.regularizedRadialCutoff_radial_slope_tendsto
