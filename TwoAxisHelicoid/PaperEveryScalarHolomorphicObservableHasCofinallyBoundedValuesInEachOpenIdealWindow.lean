import TwoAxisHelicoid.PaperAnnularCoefficientCannotCollapseRelativeToATransverseCoefficient
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- Every open ideal window of a genuine finite-modulus annulus contains
points arbitrarily close to the inner circle at which a given scalar
holomorphic function stays uniformly bounded. The bound can depend on
the chosen window. This also applies to every scalar holomorphic test
of a vector-valued curve. -/
theorem every_ideal_window_of_a_finite_annulus_has_cofinally_bounded_holomorphic_scalar_values
    {r t:ℝ}(rp:0<r)(rt:r<t){F:ℂ→ℂ}(an:AnalyticOnNhd ℂ F {z:ℂ|r<‖z‖ ∧ ‖z‖<t})
    {u:ℂ}(hu:‖u‖=r){V:Set ℂ}(nh:V∈𝓝 u):
    ∃B>0,∀d>r,∃z∈V,r<‖z‖ ∧ ‖z‖<min d t ∧ ‖F z‖≤B:=by
  by_contra! unbounded
  have small(η:ℝ)(ep:0<η):∃d>r,∀z∈V,r<‖z‖→‖z‖<d→F z≠0 ∧ ‖(1:ℂ)‖<η*‖F z‖:=by
    obtain ⟨d,rd,large⟩:=unbounded η⁻¹ (inv_pos.mpr ep)
    refine ⟨min d t,lt_min rd rt,?_⟩
    intro z w lr up
    have big:=large z w lr up
    have pos:0<‖F z‖:=(inv_pos.mpr ep).trans big
    refine ⟨norm_pos_iff.mp pos,?_⟩
    rw [norm_one]
    simpa only [mul_inv_cancel₀ ep.ne'] using mul_lt_mul_of_pos_left big ep
  have zero:=annular_coefficient_zero_of_uniform_relative_decay_on_an_ideal_neighborhood (f:=fun _=>1) rp rt
    (fun _ _=>analyticAt_const) an hu nh small
  let a:ℝ:=(r+t)/2
  have pos:0<a:=by dsimp [a];linarith
  have zmem:(a:ℂ)∈{z:ℂ|r<‖z‖ ∧ ‖z‖<t}:=by
    simp only [mem_ofPred_eq,norm_real,Real.norm_eq_abs,abs_of_pos pos];dsimp [a];constructor <;> linarith
  exact one_ne_zero (zero zmem)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_ideal_window_of_a_finite_annulus_has_cofinally_bounded_holomorphic_scalar_values
