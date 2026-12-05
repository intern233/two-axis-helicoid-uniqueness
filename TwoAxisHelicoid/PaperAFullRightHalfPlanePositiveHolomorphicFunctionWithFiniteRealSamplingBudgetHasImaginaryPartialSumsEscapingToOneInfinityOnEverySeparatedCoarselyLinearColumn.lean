import TwoAxisHelicoid.PaperOneTrueHerglotzLawHasAnExplicitRealConjugateDriftAndANonzeroFiniteUpperWindowOfWeightedCauchyMassForEverySummablePositiveColumn
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
/-- A strictly positive limiting increment forces escape of the actual (unaveraged) partial sums. -/
theorem partial_sums_tend_to_positive_infinity_of_strict_positive_increment_limit
    (v:ℕ→ℝ){d:ℝ}(dp:0<d)(lim:Tendsto v atTop (𝓝 d)):Tendsto (fun N:ℕ=>∑k∈Finset.range N,v k) atTop atTop:=by
  have prod:=tendsto_natCast_atTop_atTop.atTop_mul_pos dp lim.cesaro
  apply prod.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have nz:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  simp only [←mul_assoc,mul_inv_cancel₀ nz,one_mul]
/-- A positive holomorphic function on the full right halfplane with summable real parts on an ascending bounded-width column cannot have even one finite cluster value for the partial sums of its imaginary parts. The signed sums tend to the same extended infinity along the entire column. -/
theorem a_positive_holomorphic_full_right_halfplane_function_with_a_finite_real_column_budget_has_imaginary_partial_sums_escaping_to_one_fixed_infinity
    (G:ℂ→ℂ)(an:AnalyticOnNhd ℂ G {w|0<w.re})(pos:∀w,0<w.re→0<(G w).re)
    (w:ℕ→ℂ){e M B δ:ℝ}(ep:0<e)(bp:0<B)(δp:0<δ)(wall:∀k,e≤(w k).re ∧ (w k).re≤M)
    (step:∀k,(w (k+1)).im≤(w k).im+B)(space:∀i j:ℕ,i≤j→δ*((j-i:ℕ):ℝ)≤(w j).im-(w i).im)
    (reach:∀k,|(w k).im|≤B*(k+1))(sum:Summable fun k=>(G (w k)).re):
    Tendsto (fun N:ℕ=>∑k∈Finset.range N,(G (w k)).im) atTop atTop ∨
      Tendsto (fun N:ℕ=>∑k∈Finset.range N,(G (w k)).im) atTop atBot:=by
  have rise:Tendsto (fun k=>(w k).im) atTop atTop:=by
    apply tendsto_atTop_mono (f:=fun k:ℕ=>(w 0).im+δ*k)
    · intro k
      have h:=space 0 k (Nat.zero_le _)
      simp only [Nat.sub_zero] at h
      linarith
    · exact tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop δp)
  obtain ⟨d,μ,nz,upper,ki,im,small⟩:=the_true_right_herglotz_conjugate_on_a_summable_positive_column_equals_one_fixed_real_drift_minus_the_uncompensated_odd_response_of_one_nonzero_boundary_measure G an pos w ep bp wall step rise reach sum
  have cpos:0<(G 1).re:=pos _ (by simp)
  have lim:Tendsto (fun k=>(G (w k)).im) atTop (𝓝 d):=by
    have h:=(tendsto_const_nhds (x:=d)).sub ((tendsto_const_nhds (x:=(G 1).re)).mul small)
    simp only [mul_zero,sub_zero] at h
    exact h.congr (fun k=>(im k).symm)
  rcases lt_trichotomy d 0 with neg|zero|positive
  · right
    have h:=partial_sums_tend_to_positive_infinity_of_strict_positive_increment_limit (fun k=> -(G (w k)).im) (neg_pos.mpr neg) lim.neg
    apply (tendsto_neg_atTop_atBot.comp h).congr
    intro n
    change -(∑k∈Finset.range n,-(G (w k)).im)=_
    rw [Finset.sum_neg_distrib,neg_neg]
  · right
    obtain ⟨l,below,mass⟩:=a_nonzero_real_measure_has_nonzero_mass_on_some_upper_ray_below_every_finite_threshold μ nz (w 0).im
    have escape:=the_integrated_odd_cauchy_kernel_on_a_coarsely_linear_right_halfplane_sampling_column_has_positive_divergent_partial_sums_from_any_nonzero_finite_right_tail μ (fun k=>(w k).re) (fun k=>(w k).im) ep δp bp (fun k=>(wall k).1) (fun k=>by rw [abs_of_pos (ep.trans_le (wall k).1)];exact (wall k).2) below space (fun k=>(le_abs_self _).trans (reach k)) (upper l) mass ki
    apply (tendsto_neg_atTop_atBot.comp (escape.const_mul_atTop cpos)).congr
    intro n
    simp only [Function.comp_apply,im,zero,zero_sub,Finset.sum_neg_distrib,←Finset.mul_sum]
  · exact Or.inl (partial_sums_tend_to_positive_infinity_of_strict_positive_increment_limit _ positive lim)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_holomorphic_full_right_halfplane_function_with_a_finite_real_column_budget_has_imaginary_partial_sums_escaping_to_one_fixed_infinity
