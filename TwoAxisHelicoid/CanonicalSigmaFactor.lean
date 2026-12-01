import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# The actual genus-two canonical Weierstrass factor

The factor is (1-u) exp(u+u²/2). Its third-order departure from 1 is
proved by differentiating this literal expression and its analytic Taylor
series, for use in the classical sigma product.
-/

namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology

noncomputable def sigmaCanonicalFactor (u : ℂ) : ℂ :=
  (1-u)*Complex.exp (u+u^2/2)

theorem sigmaCanonicalFactor_analyticAt (u : ℂ) : AnalyticAt ℂ sigmaCanonicalFactor u := by
  unfold sigmaCanonicalFactor
  exact (analyticAt_const.sub analyticAt_id).mul
    ((analyticAt_id.add (analyticAt_id.pow 2).div_const).cexp)

theorem sigmaCanonicalFactor_hasDerivAt (u : ℂ) :
    HasDerivAt sigmaCanonicalFactor (-u^2*Complex.exp (u+u^2/2)) u := by
  have h := ((hasDerivAt_id u).const_sub 1).mul
    (((hasDerivAt_id u).add ((hasDerivAt_id u).pow 2 |>.div_const 2)).cexp)
  convert h using 1
  · rfl
  · simp only [Pi.add_apply,Pi.pow_apply,id_eq]
    ring

theorem sigmaCanonicalFactor_zero : sigmaCanonicalFactor 0=1 := by
  simp [sigmaCanonicalFactor]

private theorem factor_second_zero : iteratedDeriv 2 sigmaCanonicalFactor 0=0 := by
  have he : deriv sigmaCanonicalFactor=fun u => -u^2*Complex.exp (u+u^2/2) :=
    funext (fun u => (sigmaCanonicalFactor_hasDerivAt u).deriv)
  have h := (((hasDerivAt_id (0:ℂ)).pow 2).neg).mul
    (((hasDerivAt_id (0:ℂ)).add ((hasDerivAt_id (0:ℂ)).pow 2 |>.div_const 2)).cexp)
  rw [show 2=1+1 by rfl,iteratedDeriv_succ',iteratedDeriv_one,he]
  simpa [Pi.add_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,id_eq] using! h.deriv


/-- A genuine uniform cubic bound around the origin. -/
theorem sigmaCanonicalFactor_cubic_bound :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ u : ℂ, ‖u‖<δ →
      ‖sigmaCanonicalFactor u-1‖≤C*‖u‖^3 := by
  obtain ⟨A,ha,he⟩ := (sigmaCanonicalFactor_analyticAt 0).exists_eventuallyEq_sum_add_pow_mul 3
  have hfirst : iteratedDeriv 1 sigmaCanonicalFactor 0=0 := by
    simpa only [iteratedDeriv_one,zero_pow (by norm_num : (2:ℕ)≠0),neg_zero,zero_mul]
      using (sigmaCanonicalFactor_hasDerivAt 0).deriv
  have hEq : ∀ᶠ u in 𝓝 (0:ℂ), sigmaCanonicalFactor u=1+u^3*A u := by
    filter_upwards [he] with u hu
    simpa [Finset.sum_range_succ,iteratedDeriv_zero,sigmaCanonicalFactor_zero,
      hfirst,factor_second_zero,Nat.factorial,smul_eq_mul] using! hu

  have hC : ∀ᶠ u in 𝓝 (0:ℂ), ‖A u‖<‖A 0‖+1 :=
    ha.continuousAt.norm.eventually_lt_const (by linarith)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hEq.and hC)
  refine ⟨δ,‖A 0‖+1,hδ,by positivity,fun u hu => ?_⟩
  obtain ⟨huEq,huC⟩ := hball (by simpa only [Metric.mem_ball,dist_zero_right] using hu)
  rw [huEq,add_sub_cancel_left,norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_left huC.le (pow_nonneg (norm_nonneg _) _)).trans_eq (mul_comm _ _)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sigmaCanonicalFactor_cubic_bound
