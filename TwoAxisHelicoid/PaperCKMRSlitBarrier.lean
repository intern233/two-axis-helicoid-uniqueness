import TwoAxisHelicoid.PaperVerticalIntervalRado
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Metric Topology InnerProductSpace
open scoped Topology ContDiff

/-- Interval sections, even allowing an empty section, leave a whole
vertical ray outside the domain at every missing point. Rotating that
ray gives the standard complex plane slit along the negative real axis. -/
theorem interval_section_avoids_ray {U : Set ℂ} {q : ℂ} (miss : q∉U)
    (interval : IsPreconnected {t : ℝ | (⟨q.re,t⟩:ℂ)∈U}) :
    ∃ e : ℂ, ‖e‖=1 ∧ ∀ z∈U, e*(z-q)∈slitPlane := by
  let J := {t : ℝ | (⟨q.re,t⟩:ℂ)∈U}
  have qbad : q.im∉J := miss
  by_cases above : ∃ t∈J, q.im<t
  · obtain ⟨t,ht,lt⟩ := above
    refine ⟨-I,by simp,?_⟩
    intro z zu
    rw [Complex.mem_slitPlane_iff]
    by_cases eq : z.re=q.re
    · left
      have h : z.im∈J := by change (⟨q.re,z.im⟩:ℂ)∈U; rwa [← eq]
      have higher : q.im<z.im := lt_of_not_ge (fun below =>
        qbad (interval.ordConnected.out h ht (show q.im∈Icc z.im t from ⟨below,lt.le⟩)))
      simpa only [neg_mul,neg_re,I_mul_re,neg_neg,sub_im,sub_pos] using higher
    · right
      simp only [neg_mul,neg_im,I_mul_im,sub_re,neg_ne_zero,sub_ne_zero]
      exact eq
  · refine ⟨I,by simp,?_⟩
    intro z zu
    rw [Complex.mem_slitPlane_iff]
    by_cases eq : z.re=q.re
    · left
      have h : z.im∈J := by change (⟨q.re,z.im⟩:ℂ)∈U; rwa [← eq]
      have below : z.im<q.im := lt_of_le_of_ne (le_of_not_gt (fun hi => above ⟨_,h,hi⟩)) (fun e => qbad (e ▸ h))
      simpa only [I_mul_re,sub_im,neg_sub,sub_pos] using below
    · right
      simpa only [I_mul_im,sub_re,sub_ne_zero] using eq

def slitHeightRoot (z : ℂ) : ℝ := (z ^ (((1/4:ℝ):ℂ))).re

/-- On the full slit plane this single-valued harmonic function is
bounded below by half the fourth root of radius and vanishes at zero. -/
theorem slit_height_root_lower (z : ℂ) : ‖z‖^(1/4:ℝ)/2 ≤ slitHeightRoot z := by
  by_cases nz : z=0
  · subst z
    norm_num [slitHeightRoot,Real.zero_rpow]
  have argbound : |arg z*(1/4)|≤Real.pi/3 := by
    apply abs_le.mpr
    constructor <;> linarith [neg_pi_lt_arg z,arg_le_pi z,Real.pi_pos]
  have trig : 1/2≤Real.cos (arg z*(1/4)) := by
    rw [← Real.cos_pi_div_three,← Real.cos_abs (arg z*(1/4))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) argbound
  rw [slitHeightRoot,Complex.cpow_def_of_ne_zero nz,Complex.exp_re,mul_re,mul_im,ofReal_re,ofReal_im,
    mul_zero,sub_zero,mul_zero,zero_add,Complex.log_re,Complex.log_im,← Real.rpow_def_of_pos (norm_pos_iff.mpr nz)]
  nlinarith [mul_le_mul_of_nonneg_left trig (Real.rpow_nonneg (norm_nonneg z) (1/4))]

theorem slit_height_root_tends_zero {q e : ℂ} :
    Tendsto (fun z => slitHeightRoot (e*(z-q))) (𝓝 q) (𝓝 0) := by
  have c : ContinuousAt (fun z : ℂ => z ^ (((1/4:ℝ):ℂ))) 0 :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
  have first : Tendsto (fun z : ℂ => e*(z-q)) (𝓝 q) (𝓝 0) := by
    have hh : Continuous (fun z : ℂ => e*(z-q)) := continuous_const.mul (continuous_id.sub continuous_const)
    simpa using hh.tendsto q
  have t := continuous_re.continuousAt.tendsto.comp (c.tendsto.comp first)
  simpa [slitHeightRoot,Function.comp_def] using t

theorem slit_height_root_harmonic {e q z : ℂ} (inside : e*(z-q)∈slitPlane) :
    HarmonicAt (fun w => slitHeightRoot (e*(w-q))) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => e*(w-q)) z := analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  exact (h.cpow (analyticAt_const (v:=(((1/4:ℝ):ℂ)))) inside).harmonicAt_re

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.interval_section_avoids_ray
#print axioms TwoAxisHelicoid.Paper.slit_height_root_lower
#print axioms TwoAxisHelicoid.Paper.slit_height_root_harmonic
