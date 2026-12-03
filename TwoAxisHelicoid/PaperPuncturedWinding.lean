import TwoAxisHelicoid.PuncturedGaussLogFactorization
import TwoAxisHelicoid.AntiholomorphicPunctureGerm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ComplexConjugate

/-- An integer power which is cancelled by a single-valued holomorphic exponential
on a punctured neighbourhood necessarily has zero exponent. -/
theorem zero_winding_of_punctured_exponential {m : ℤ} (A : ℂ → ℂ)
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ A z ∧ z^m * exp (A z) = 1) : m = 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp hd
  let U := {w : ℂ | w.re < Real.log r}
  have op : IsOpen U := isOpen_lt continuous_re continuous_const
  have pc : IsPreconnected U := (convex_halfSpace_re_lt (Real.log r)).isPreconnected
  let K := fun w : ℂ => (m:ℂ)*w+A (exp w)
  have tail (w : ℂ) (hw : w∈U) : DifferentiableAt ℂ A (exp w) ∧ (exp w)^m * exp (A (exp w)) = 1 := by
    apply hs
    refine ⟨?_,exp_ne_zero _⟩
    rw [mem_ball_zero_iff,norm_exp,← Real.exp_log hr]
    exact Real.exp_lt_exp.mpr hw
  have dh (w : ℂ) (hw : w∈U) : DifferentiableAt ℂ K w :=
    ((differentiableAt_id.const_mul (m:ℂ)).add ((tail w hw).1.comp w (Complex.differentiable_exp w)))
  have unit (w : ℂ) (hw : w∈U) : exp (K w) = 1 := by
    simpa only [K,exp_add,exp_int_mul] using (tail w hw).2
  have zero (w : ℂ) (hw : w∈U) : deriv K w = 0 := by
    have eq : (fun z => exp (K z)) =ᶠ[𝓝 w] (fun _ => (1:ℂ)) := by
      filter_upwards [op.mem_nhds hw] with z hz using unit z hz
    have d := (dh w hw).hasDerivAt.cexp
    have h := d.congr_of_eventuallyEq eq.symm
    have val := h.unique (hasDerivAt_const w (1:ℂ))
    exact (mul_eq_zero.mp val).resolve_left (exp_ne_zero _)
  let b : ℂ := ((Real.log r-1:ℝ):ℂ)
  let T : ℂ := 2*Real.pi*I
  have base : b ∈ U := by change Real.log r - 1 < Real.log r; linarith
  have shifted : b+T ∈ U := by simpa [U,T,Complex.mul_re,Complex.mul_im] using base
  have same := op.is_const_of_deriv_eq_zero (𝕜 := ℂ) pc
    (fun z hz => (dh z hz).differentiableWithinAt) zero shifted base
  change (m:ℂ)*(b+T)+A (exp (b+T))=(m:ℂ)*b+A (exp b) at same
  rw [show exp (b+T)=exp b from exp_periodic _] at same
  have nT : T≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have zm : (m:ℂ) * T = 0 := by linear_combination same
  exact_mod_cast (mul_eq_zero.mp zm).resolve_right nT

end TwoAxisHelicoid.Paper
