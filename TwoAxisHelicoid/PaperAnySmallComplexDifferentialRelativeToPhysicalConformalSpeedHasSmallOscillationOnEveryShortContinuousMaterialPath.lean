import TwoAxisHelicoid.PaperIntervalLocalFluxBound
import TwoAxisHelicoid.PaperConformalPointwiseFluxChord
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology unitInterval NNReal

/-- Relative differential control of a complex observable gives a local
physical chord bound at the base point without a second derivative bound. -/
theorem a_small_complex_differential_in_a_regular_conformal_chart_has_small_local_physical_chords
    (X:ℂ→E3)(F:ℂ→ℂ)(z:ℂ){A:ℂ→L[ℝ]E3}{D:ℂ→L[ℝ]ℂ}{s η:ℝ}
    (sp:0<s)(ep:0<η)(dx:HasFDerivAt X A z)(df:HasFDerivAt F D z)
    (speed:∀v:ℂ,‖A v‖=s*‖v‖)(small:∀v:ℂ,‖D v‖≤η*(s*‖v‖)):
    ∀ᶠ w in 𝓝 z,‖F w-F z‖≤(4*η)*dist (X w) (X z):=by
  filter_upwards [dx.isLittleO.bound (half_pos sp),df.isLittleO.bound (mul_pos ep sp)] with w xrem frem
  change ‖X w-X z-A (w-z)‖ ≤ s /2*‖w-z‖ at xrem
  change ‖F w-F z-D (w-z)‖≤η*s*‖w-z‖ at frem
  have upper:=norm_le_norm_add_norm_sub (D (w-z)) (F w-F z)
  rw [norm_sub_rev (D _) (F w-F z)] at upper
  have lower:=norm_le_norm_add_norm_sub (X w-X z) (A (w-z))
  rw [speed] at lower
  have lower':s*‖w-z‖≤2*‖X w-X z‖:=by linarith
  rw [dist_eq_norm]
  nlinarith [small (w-z),mul_le_mul_of_nonneg_left lower' ep.le]

/-- Integrate local physical chord estimates along a continuous material
path whose physical parametrization is Lipschitz. -/
theorem complex_observable_oscillation_along_a_material_path_of_bounded_physical_speed
    (X:ℂ→E3)(F:ℂ→ℂ)(γ:C(unitInterval,ℂ)){L:ℝ≥0}{η:ℝ}(non:0≤η)
    (co:Continuous (F ∘ γ))(lip:LipschitzWith L (X ∘ γ))
    (loc:∀t:unitInterval,∀ᶠ w in 𝓝 (γ t),‖F w-F (γ t)‖≤η*dist (X w) (X (γ t))):
    ‖F (γ 1)-F (γ 0)‖≤η*(L:ℝ):=by
  let h:=fun t:unitInterval=>‖F (γ t)-F (γ 0)‖
  have ch:Continuous h:=(co.sub continuous_const).norm
  have est:=unit_interval_flux_bound_of_local_chords h ch (η*(L:ℝ)) (by
    intro t
    filter_upwards [γ.continuous.continuousAt.eventually (loc t)] with u hu
    have rev:=abs_norm_sub_norm_le (F (γ u)-F (γ 0)) (F (γ t)-F (γ 0))
    rw [sub_sub_sub_cancel_right] at rev
    have len:=lip.dist_le_mul u t
    change dist (X (γ u)) (X (γ t))≤(L:ℝ)*dist u t at len
    exact rev.trans (hu.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left len non)))
  simpa only [h,sub_self,norm_zero,sub_zero,abs_of_nonneg (norm_nonneg _)] using est
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_small_complex_differential_in_a_regular_conformal_chart_has_small_local_physical_chords
#print axioms TwoAxisHelicoid.Paper.complex_observable_oscillation_along_a_material_path_of_bounded_physical_speed
