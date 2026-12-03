import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology ComplexConjugate

/-- The radial difference quotients at a boundary contact with the unit disk
give the elementary boundary form of the Schwarz lemma. -/
theorem disk_boundary_schwarz_lower {f : ℂ → ℂ} {p q : ℂ} {R : ℝ}
    (rp : 0<R) (rad : dist q p=R) (touch : ‖f q‖=1) (df : DifferentiableAt ℂ f q)
    (schwarz : ∀ z∈ball p R, ‖f z‖ ≤ dist z p/R) :
    1 ≤ R*‖deriv f q‖ := by
  let x := fun t : ℝ => q + (t:ℂ)*(p-q)
  have d : ‖p-q‖ = R := by rw [← dist_eq_norm,dist_comm,rad]
  have dn : p-q ≠ 0 := norm_pos_iff.mp (d ▸ rp)
  have path : Tendsto x (𝓝[>] (0:ℝ)) (𝓝[≠] q) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have c : Continuous x := by dsimp only [x]; fun_prop
      simpa only [x,ofReal_zero,zero_mul,add_zero] using
        (c.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change q+(t:ℂ)*(p-q) ≠ q
      simpa only [ne_eq,add_eq_left,mul_eq_zero,ofReal_eq_zero] using
        (not_or.mpr ⟨(show 0<t from ht).ne',dn⟩)
  have lower : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 ≤ R*‖slope f q (x t)‖ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t pos small
    have tp : 0<t := pos
    have t1 : t<1 := small
    have r1 : dist (x t) q=t*R := by
      simp only [x,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp,d]
    have r2 : dist (x t) p=(1-t)*R := by
      have e : x t-p = ((t:ℂ)-1)*(p-q) := by dsimp [x]; ring
      rw [dist_eq_norm,e,norm_mul,d,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr t1)]
      ring
    have near : x t∈ball p R := by rw [mem_ball,r2]; nlinarith [mul_pos tp rp]
    have bound := schwarz _ near
    rw [r2,mul_div_cancel_right₀ _ rp.ne'] at bound
    have delta : t ≤ ‖f (x t) - f q‖ := by
      have h := norm_sub_norm_le (f q) (f (x t))
      rw [touch,norm_sub_rev] at h
      linarith
    have nz : 0<t*R := mul_pos tp rp
    rw [slope_def_field,norm_div,show ‖x t-q‖=t*R by simpa only [dist_eq_norm] using r1,← mul_div_assoc]
    apply (le_div_iff₀ nz).2
    rw [one_mul,mul_comm t]
    exact mul_le_mul_of_nonneg_left delta rp.le
  have conv : Tendsto (fun t => R*‖slope f q (x t)‖) (𝓝[>] (0:ℝ)) (𝓝 (R*‖deriv f q‖)) :=
    tendsto_const_nhds.mul ((df.hasDerivAt.tendsto_slope.comp path).norm)
  exact ge_of_tendsto conv lower

end TwoAxisHelicoid.Paper
