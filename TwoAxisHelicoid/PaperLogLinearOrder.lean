import TwoAxisHelicoid.PolynomialHeightMeromorphic
import TwoAxisHelicoid.AlignedEndDoublePoles

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

/-- A punctured holomorphic logarithm with linear growth of its real part in
the reciprocal coordinate has at most a simple pole. Arbitrarily high real
parts then force precisely a simple pole and a double pole of its derivative. -/
theorem simple_log_pole_of_linear_real_growth {H : ℂ → ℂ} {R C : ℝ} (rp : 0<R) (cp : 0<C)
    (hol : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → DifferentiableAt ℂ H z)
    (bound : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → |(H z).re|≤C/‖z‖)
    (high : ∀ A : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), A < (H z).re) :
    MeromorphicAt H 0 ∧ meromorphicOrderAt H 0 = ((-1:ℤ):WithTop ℤ) ∧
    MeromorphicAt (deriv H) 0 ∧ meromorphicOrderAt (deriv H) 0 = ((-2:ℤ):WithTop ℤ) := by
  have bound' : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → |(H z).re|≤C/‖z‖^1 := by simpa only [pow_one] using bound
  have m := meromorphic_of_polynomial_real_height rp cp 1 hol bound'
  have neg : meromorphicOrderAt H 0 < 0 := by
    by_contra! ge
    obtain ⟨c,t⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg m).mpr ge
    have lim := (continuous_re.continuousAt.tendsto.comp t).eventually (gt_mem_nhds (lt_add_one c.re))
    obtain ⟨z,large,small⟩ := ((high (c.re+1)).and_eventually lim).exists
    exact (not_lt_of_ge large.le) small
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp neg.ne_top
  have nn : n < 0 := WithTop.coe_lt_coe.mp (by rw [hn,WithTop.coe_zero]; exact neg)
  have hn' : meromorphicOrderAt H 0 = (n:WithTop ℤ) := hn.symm
  have dord := meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (n := n) (by exact_mod_cast nn.ne) hn'
  let f := (id:ℂ → ℂ)*id*deriv H
  have g : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖f z‖≤32*C := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (half_pos rp))] with z nz small
    have zp : 0<‖z‖ := norm_pos_iff.mpr nz
    have h := polynomial_real_height_derivative_bound cp 1 hol bound' zp (mem_ball_zero_iff.mp small)
    have h' : ‖deriv H z‖ * ‖z‖^2 ≤ 32*C := (le_div_iff₀ (sq_pos_of_pos zp)).mp (by norm_num at h ⊢; exact h)
    simpa only [f,Pi.mul_apply,id_eq,norm_mul,pow_two,mul_comm,mul_left_comm,mul_assoc] using h'
  have ord : 0 ≤ meromorphicOrderAt f 0 := by
    by_contra! nv
    have far := (tendsto_norm_cobounded_atTop.comp (tendsto_cobounded_of_meromorphicOrderAt_neg nv)).eventually_gt_atTop (32*C)
    obtain ⟨z,low,large⟩ := (g.and far).exists
    exact large.not_ge low
  have m1 := (analyticAt_id (𝕜 := ℂ) (z := (0:ℂ))).meromorphicAt
  change 0 ≤ meromorphicOrderAt ((id:ℂ → ℂ)*id*deriv H) 0 at ord
  rw [meromorphicOrderAt_mul (m1.mul m1) m.deriv,meromorphicOrderAt_mul m1 m1,meromorphicOrderAt_id,dord] at ord
  have lifted : ((0:ℤ):WithTop ℤ) ≤ ((1+1+(n-1):ℤ):WithTop ℤ) := by
    simpa only [WithTop.coe_add,WithTop.coe_one,WithTop.coe_zero] using ord
  have zz : (0:ℤ) ≤ 1+1+(n-1) := WithTop.coe_le_coe.mp lifted
  have eq : n = -1 := by omega
  subst n
  exact ⟨m,hn',m.deriv,dord⟩

end TwoAxisHelicoid.Paper
