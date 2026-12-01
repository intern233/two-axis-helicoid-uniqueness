import TwoAxisHelicoid.LocalMetricJacobi
import TwoAxisHelicoid.PolarLengthCalculus

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric
open scoped Topology ContDiff TwoAxisHelicoid.PlateauOperators

@[simp] theorem polarCartesian_norm (z : ℂ) : ‖polarCartesian z‖=|z.re| := by
  simp only [polarCartesian,norm_smul,Real.norm_eq_abs,polarUnitDirection_norm,mul_one]

theorem radialPartial_congr_germ {f g : ℂ → ℝ} {z : ℂ}
    (same : f=ᶠ[𝓝 z] g) : radialPartial f=ᶠ[𝓝 z] radialPartial g := by
  filter_upwards [same.fderiv (𝕜 := ℝ)] with w hw
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) hw

/-- The actual density and all its local derivatives are unchanged
inside the disk where the metric extension agrees with the metric. -/
theorem radialMetricExtension_density_germ
    (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {R : ℝ} (positiveR : 0<R)
    {z : ℂ} (inside : |z.re|<R) :
    signedPolarDensity (radialMetricExtension b R)=ᶠ[𝓝 z] signedPolarDensity b := by
  have point : polarCartesian z∈ball (0:ℂ) R := by
    rw [mem_ball_zero_iff,polarCartesian_norm]
    exact inside
  have near := polarCartesian_smooth.continuous.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds point)
  filter_upwards [near] with w hw
  unfold signedPolarDensity polarAngularFactor
  rw [radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp hw).le]

/-- A local radial Jacobi equation transfers to the concrete extension
without assuming any Jacobi equation in the transition annulus. -/
theorem radial_extensions_preserve_local_jacobi
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {V : ℂ → ℝ} {R S : ℝ}
    (positiveR : 0<R) (margin : S<R)
    (jacobi : ∀ z : ℂ,0<z.re → z.re≤S → V (polarCartesian z)*signedPolarDensity b z=
      2*radialPartial (radialPartial (signedPolarDensity b)) z)
    {z : ℂ} (positiveZ : 0<z.re) (smallZ : z.re≤S) :
    radialPotentialExtension V R (polarCartesian z)*
        signedPolarDensity (radialMetricExtension b R) z=
      2*radialPartial (radialPartial (signedPolarDensity (radialMetricExtension b R))) z := by
  have inside : |z.re|<R := by rw [abs_of_pos positiveZ]; exact smallZ.trans_lt margin
  have same := radialMetricExtension_density_germ b positiveR inside
  have second := (radialPartial_congr_germ (radialPartial_congr_germ same)).self_of_nhds
  rw [same.self_of_nhds,second,radialPotentialExtension_eq_on_inner V positiveR
    (by rw [polarCartesian_norm]; exact inside.le)]
  exact jacobi z positiveZ smallZ

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radial_extensions_preserve_local_jacobi
