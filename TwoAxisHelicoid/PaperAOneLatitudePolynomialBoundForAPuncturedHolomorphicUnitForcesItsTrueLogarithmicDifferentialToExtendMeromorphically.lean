import TwoAxisHelicoid.PaperAFinitePowerBoundOnTheLogarithmicDerivativeAtOneGaussLatitudeGivesPolynomialGrowthOfTheLogarithmicNorm
import TwoAxisHelicoid.PolynomialGaussLogFactor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology InnerProductSpace
open scoped Topology

theorem one_latitude_polynomial_control_gives_the_integer_winding_and_a_meromorphic_logarithmic_factor_of_the_actual_punctured_unit
    {g:ℂ→ℂ}{D:ℝ}(k:ℕ)(c:ℝ)(dp:0≤D)
    (data:∀ᶠ z in 𝓝[≠](0:ℂ),AnalyticAt ℂ g z ∧ g z≠0 ∧
      (Real.log ‖g z‖=c → ‖z‖^(k+2)*‖logDeriv g z‖≤D)):
    ∃(n:ℤ)(F:ℂ→ℂ),MeromorphicAt F 0 ∧ MeromorphicAt (logDeriv g) 0 ∧
      ∀ᶠ z in 𝓝[≠](0:ℂ),HasDerivAt F (logDeriv g z-(n:ℂ)/z) z ∧ g z=z^n*exp (F z):=by
  obtain ⟨R,C,rp,cp,all⟩:=polynomial_control_of_a_punctured_gauss_logarithmic_derivative_on_one_prescribed_latitude_controls_the_full_logarithmic_norm k c dp data
  apply punctured_unit_meromorphic_log_factor cp k (data.mono (fun _ h=>⟨h.1,h.2.1⟩))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp)] with z nz sm
  exact (all z (norm_pos_iff.mpr nz) (mem_ball_zero_iff.mp sm)).2.2

theorem a_finite_polynomial_derivative_bound_on_one_gauss_latitude_forces_the_logarithmic_differential_of_a_punctured_holomorphic_unit_to_extend_meromorphically
    {g:ℂ→ℂ}{D:ℝ}(k:ℕ)(c:ℝ)(dp:0≤D)
    (data:∀ᶠ z in 𝓝[≠](0:ℂ),AnalyticAt ℂ g z ∧ g z≠0 ∧
      (Real.log ‖g z‖=c → ‖z‖^(k+2)*‖logDeriv g z‖≤D)):
    MeromorphicAt (logDeriv g) 0:=by
  obtain ⟨_,_,_,m,_⟩:=one_latitude_polynomial_control_gives_the_integer_winding_and_a_meromorphic_logarithmic_factor_of_the_actual_punctured_unit k c dp data
  exact m
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_latitude_polynomial_control_gives_the_integer_winding_and_a_meromorphic_logarithmic_factor_of_the_actual_punctured_unit
#print axioms TwoAxisHelicoid.Paper.a_finite_polynomial_derivative_bound_on_one_gauss_latitude_forces_the_logarithmic_differential_of_a_punctured_holomorphic_unit_to_extend_meromorphically
