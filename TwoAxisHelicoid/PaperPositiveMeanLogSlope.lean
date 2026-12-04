import TwoAxisHelicoid.PaperQuarterCircleExponentialError
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

/-- A nonnegative differentiable function on the positive ray cannot
have logarithmic radial derivative bounded above by a strictly
negative constant throughout a tail. -/
theorem nonnegative_mean_arbitrarily_large_log_slope (f:ℝ→ℝ)
    (nonneg:∀r:ℝ,0<r→0≤f r)(diff:∀r:ℝ,0<r → DifferentiableAt ℝ f r)
    {ε:ℝ}(ep:0<ε)(R:ℝ):∃r:ℝ,R<r ∧ 0<r ∧ -ε<r*deriv f r:=by
  by_contra! bad
  let a:=max R 0
  have ap:0≤a:=le_max_right _ _
  let g(r:ℝ):=f r+ε*Real.log r
  have dg(r:ℝ)(ar:a<r):HasDerivAt g (deriv f r+ε*r⁻¹) r:=
    ((diff r (ap.trans_lt ar)).hasDerivAt.add ((Real.hasDerivAt_log (ap.trans_lt ar).ne').const_mul ε))
  have anti:AntitoneOn g (Ioi a):=antitoneOn_of_deriv_nonpos (convex_Ioi a)
    (fun r hr=>(dg r hr).continuousAt.continuousWithinAt)
    (fun r hr=>(dg r (interior_subset hr)).differentiableAt.differentiableWithinAt) (by
      intro r hr
      have ar:a<r:=interior_subset hr
      have rp:0<r:=ap.trans_lt ar
      rw [(dg r ar).deriv]
      apply nonpos_of_mul_nonpos_right _ rp
      have h:=bad r ((le_max_left R 0).trans_lt ar) rp
      rw [mul_add,←mul_assoc,mul_comm r ε,mul_assoc,mul_inv_cancel₀ rp.ne',mul_one]
      linarith)
  let t:=a+1
  have at₀:a<t:=by dsimp [t];linarith
  obtain ⟨r,rt,gr⟩:=((eventually_gt_atTop t).and (Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop (g t/ε)))).exists
  have ar:=at₀.trans rt
  have order:=anti at₀ ar rt.le
  have big:g t<ε*Real.log r:=by simpa only [mul_comm ε] using (div_lt_iff₀ ep).mp gr
  change f r+ε*Real.log r≤_ at order
  linarith [nonneg r (ap.trans_lt ar)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonnegative_mean_arbitrarily_large_log_slope
