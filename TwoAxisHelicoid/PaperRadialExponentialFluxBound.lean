import TwoAxisHelicoid.PaperPositiveMeanLogSlope

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology

/-- The conjugate-flux variation of a continuous outward ray is
bounded by the change in projected radius when its speed satisfies the
corresponding exponential bound at positive times. -/
theorem radial_exponential_flux_difference (f:ℝ→ℝ)(c:ℝ)
    (hf:ContinuousOn f (Ici 0))(df:∀t:ℝ,0<t→DifferentiableAt ℝ f t ∧
      |deriv f t|≤c*Real.exp t){t:ℝ}(ht:0≤t):
    |f t-f 0|≤c*(Real.exp t-1):=by
  have mon(σ:ℝ)(sign:σ=1 ∨ σ= -1):MonotoneOn (fun t:ℝ=>c*Real.exp t+σ*f t) (Ici 0):=by
    have deriv₀(q:ℝ)(pq:0<q):HasDerivAt (fun t:ℝ=>c*Real.exp t+σ*f t)
        (c*Real.exp q+σ*deriv f q) q:=((Real.hasDerivAt_exp q).const_mul c).add ((df q pq).1.hasDerivAt.const_mul σ)
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
      ((continuousOn_const.mul Real.continuous_exp.continuousOn).add (continuousOn_const.mul hf))
    · intro q hq
      exact (deriv₀ q (by simpa only [interior_Ici,mem_Ioi] using hq)).differentiableAt.differentiableWithinAt
    · intro q hq
      have pq:0<q:=by simpa only [interior_Ici,mem_Ioi] using hq
      change 0≤deriv (fun t:ℝ=>c*Real.exp t+σ*f t) q
      rw [(deriv₀ q pq).deriv]
      have bd:=abs_le.mp (df q pq).2
      rcases sign with rfl|rfl <;> linarith
  have lo:=mon 1 (Or.inl rfl) (show (0:ℝ)∈Ici 0 from by simp) ht ht
  have hi:=mon (-1) (Or.inr rfl) (show (0:ℝ)∈Ici 0 from by simp) ht ht
  simp only [Real.exp_zero,mul_one,one_mul,neg_one_mul] at lo hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.radial_exponential_flux_difference
